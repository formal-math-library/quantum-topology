/-
The first Chern class of the tautological line bundle.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.LineBundle
import Canon.Lemmas.FurtherNotions.ChernClass.PointIntegral
import Canon.Models.FurtherNotions.SubspaceFamily

/-!
# The tautological line bundle

The first Chern class of the tautological line bundle over the projective line is minus the class of
a point.

## Main definitions

* `FurtherNotions.ChernClass.tautologicalLine`: the tautological line bundle over the projective line.

## Main results

* `FurtherNotions.ChernClass.isChernClasses_tautologicalLine_iff`.
-/

open Set AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  GromovWitten

noncomputable section

namespace FurtherNotions.ChernClass

/-- The projective line is a Hausdorff space. -/
instance : T2Space (ProjectiveCompletion ℂ) := ⟨by
  rintro ⟨⟨⟨x, t⟩, hx⟩⟩ ⟨⟨⟨y, s⟩, hy⟩⟩ h
  have h0 (q : {q : ℂ × ℂ // (0 : ℂ) • q.1 ≠ q.1 ∨ q.2 ≠ 0}) : ‖q.1.1‖ + ‖q.1.2‖ ≠ 0 := by
    rcases q.2 with h | h
    · exact (add_pos_of_pos_of_nonneg (norm_pos_iff.2 fun h' => h (by simp [h']))
        (norm_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.2 h)).ne'
  let f : ProjectiveCompletion ℂ → ℝ := Quot.lift
    (fun q => ‖x * q.1.2 - t * q.1.1‖ / (‖q.1.1‖ + ‖q.1.2‖)) (by
      rintro ⟨⟨z, u⟩, -⟩ ⟨⟨_, _⟩, -⟩ ⟨a, ha, rfl, rfl⟩
      simp only [smul_eq_mul]
      rw [mul_left_comm x, mul_left_comm t, ← mul_sub, norm_mul, norm_mul, norm_mul, ← mul_add,
        mul_div_mul_left _ _ (norm_ne_zero_iff.2 ha)])
  have hf : Continuous f := continuous_quot_lift _ (.div (by fun_prop) (by fun_prop) h0)
  refine separated_by_continuous hf fun h' => h (Quot.sound ?_)
  have h1 : x * s = t * y := by
    have h2 : ‖x * t - t * x‖ / (‖x‖ + ‖t‖) = ‖x * s - t * y‖ / (‖y‖ + ‖s‖) := h'
    rw [mul_comm x t, sub_self, norm_zero, zero_div, eq_comm, div_eq_zero_iff,
      or_iff_left (h0 ⟨(y, s), hy⟩), norm_eq_zero, sub_eq_zero] at h2
    exact h2
  rcases eq_or_ne x 0 with rfl | hx0
  · have ht : t ≠ 0 := hx.resolve_left (by simp)
    obtain rfl : y = 0 := (mul_eq_zero.1 (h1.symm.trans (zero_mul s))).resolve_left ht
    exact ⟨s / t, div_ne_zero (hy.resolve_left (by simp)) ht, smul_zero _, div_mul_cancel₀ s ht⟩
  · refine ⟨y / x, div_ne_zero (fun hy0 => ?_) hx0, div_mul_cancel₀ y hx0, ?_⟩
    · subst hy0
      exact hy.elim (fun h => h (by simp)) fun h =>
        h ((mul_eq_zero.1 (h1.trans (mul_zero t))).resolve_left hx0)
    · rw [div_mul_eq_mul_div, mul_comm y, ← h1, mul_div_cancel_left₀ s hx0]⟩

/-- The **tautological line** over a point of the projective line `P(ℂ ⊕ ℂ)`: the vectors `(x, t)`
with `[x : t] = b`, and zero. -/
def tautologicalLine (b : ProjectiveCompletion ℂ) : Submodule ℂ (ℂ × ℂ) :=
  Submodule.span ℂ {v | ∃ h, b = .mk v.1 v.2 h}

/-- The tautological line over the line through a pair. -/
theorem tautologicalLine_toCompletion (x : CompletionCone ℂ) :
    tautologicalLine (CompletionCone.toCompletion ℂ x) = Submodule.span ℂ {x.1} := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨x.2, rfl⟩))
  rintro w ⟨h, hw⟩
  obtain ⟨t, ht⟩ := (CompletionCone.toCompletion_eq_iff (q' := ⟨w, h⟩)).1 hw
  exact Submodule.mem_span_singleton.2 ⟨t (), congrArg Subtype.val ht⟩

/-- The vectors of the tautological line are zero and those through which the line goes. -/
theorem mem_tautologicalLine_iff {b : ProjectiveCompletion ℂ} {v : ℂ × ℂ} :
    v ∈ tautologicalLine b ↔ v = 0 ∨ ∃ h, b = .mk v.1 v.2 h := by
  refine ⟨fun hv => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion ℂ).surjective b
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ((tautologicalLine_toCompletion x).le hv)
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inl (zero_smul ℂ _)
    · exact Or.inr ⟨x.2.imp (zero_smul_smul_ne · ha) (mul_ne_zero ha),
        Quot.sound ⟨a, ha, rfl, rfl⟩⟩
  · rintro (rfl | h)
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span h

/-- **The tautological lines** form a line bundle. -/
theorem isComplexOrbibundle_tautologicalLine :
    IsComplexOrbibundle (SubspaceFamily.proj tautologicalLine) 1 := by
  refine SubspaceFamily.isComplexOrbibundle_line fun b => ?_
  obtain ⟨w, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion ℂ).surjective b
  obtain ⟨f, hf⟩ : ∃ f : ℂ × ℂ →L[ℂ] ℂ, f w.1 ≠ 0 := by
    rcases w.2 with h | h
    · exact ⟨.fst ℂ ℂ ℂ, fun h0 => h ((zero_smul ℂ w.1.1).trans h0.symm)⟩
    · exact ⟨.snd ℂ ℂ ℂ, h⟩
  let F : C(CompletionCone ℂ, ℂ) := (f : C(ℂ × ℂ, ℂ)).comp ⟨_, continuous_coneVal ℂ⟩
  have hF : IsHomogeneous F := fun t x => map_smul f ((t.1 () : ℂˣ) : ℂ) x.1
  have h0 (x : CompletionCone.toCompletion ℂ ⁻¹' nonzeroLines F) : f x.1.1 ≠ 0 :=
    (toCompletion_mem_nonzeroLines_iff hF).1 x.2
  let g : C(CompletionCone.toCompletion ℂ ⁻¹' nonzeroLines F, ℂ × ℂ) :=
    ⟨fun x => (f x.1.1)⁻¹ • x.1.1, by
      have h := (continuous_coneVal ℂ).comp (continuous_subtype_val
        (p := fun x => x ∈ CompletionCone.toCompletion ℂ ⁻¹' nonzeroLines F))
      exact ((f.continuous.comp h).inv₀ h0).smul h⟩
  have hq : Topology.IsQuotientMap
      ((CompletionCone.toCompletion ℂ).restrictPreimage (nonzeroLines F)) :=
    (CompletionCone.isQuotientMap_toCompletion ℂ).restrictPreimage_isOpen (isOpen_nonzeroLines hF)
  have hg : Function.FactorsThrough g
      ((CompletionCone.toCompletion ℂ).restrictPreimage (nonzeroLines F)) := fun x y h => by
    obtain ⟨t, ht⟩ := CompletionCone.toCompletion_eq_iff.1 (congrArg Subtype.val h)
    have ht : y.1.1 = ((t () : ℂˣ) : ℂ) • x.1.1 := (congrArg Subtype.val ht).symm
    change (f x.1.1)⁻¹ • x.1.1 = (f y.1.1)⁻¹ • y.1.1
    rw [ht, map_smul, smul_eq_mul, mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  refine ⟨nonzeroLines F, isOpen_nonzeroLines hF, (toCompletion_mem_nonzeroLines_iff hF).2 hf, f,
    hq.lift g hg, fun u => ?_⟩
  obtain ⟨x, rfl⟩ := hq.surjective u
  have hx : hq.lift g hg ((CompletionCone.toCompletion ℂ).restrictPreimage (nonzeroLines F) x) =
      (f x.1.1)⁻¹ • x.1.1 := DFunLike.congr_fun (hq.lift_comp g hg) x
  rw [hx, map_smul, smul_eq_mul, inv_mul_cancel₀ (h0 x)]
  exact ⟨rfl, (tautologicalLine_toCompletion x.1).trans
    (Submodule.span_singleton_smul_eq (inv_ne_zero (h0 x)).isUnit _).symm⟩

namespace TautologicalLine

/-- The pair of a vector other than zero. -/
def toCone : C(NonzeroVector (SubspaceFamily tautologicalLine), CompletionCone ℂ) :=
  ⟨fun x => ⟨SubspaceFamily.vector x.1, ((mem_tautologicalLine_iff.1 x.1.2).resolve_left
      fun h => x.2 (SubspaceFamily.zero_smul_eq_iff.2 h)).1⟩,
    (SubspaceFamily.vector.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The vector lies on the line. -/
theorem toCompletion_toCone (x : NonzeroVector (SubspaceFamily tautologicalLine)) :
    CompletionCone.toCompletion ℂ (toCone x) = SubspaceFamily.proj _ x.1 :=
  ((mem_tautologicalLine_iff.1 x.1.2).resolve_left
    fun h => x.2 (SubspaceFamily.zero_smul_eq_iff.2 h)).2.symm

/-- A vector other than zero on its line. -/
def ofCone : C(CompletionCone ℂ, NonzeroVector (SubspaceFamily tautologicalLine)) :=
  ⟨fun w => ⟨⟨(CompletionCone.toCompletion ℂ w, w.1),
      mem_tautologicalLine_iff.2 (Or.inr ⟨w.2, rfl⟩)⟩, fun h => by
    have h' : w.1 = 0 := SubspaceFamily.zero_smul_eq_iff.1 h
    exact w.2.elim (fun h1 => h1 (by rw [h']; exact smul_zero _)) fun h1 => h1 (by rw [h']; rfl)⟩,
    (((CompletionCone.toCompletion ℂ).continuous.prodMk
      (continuous_coneVal ℂ)).subtype_mk _).subtype_mk _⟩

/-- It is equivariant. -/
theorem ofCone_smul (t : (⊤ : Subgroup (Unit → ℂˣ))) (w : CompletionCone ℂ) :
    ofCone (t • w) = MonoidHom.id _ t • ofCone w :=
  Subtype.ext (Subtype.ext
    (Prod.ext (CompletionCone.toCompletion_eq_iff.2 ⟨t.1, rfl⟩).symm rfl))

/-- The vectors on a line, as an orbit. -/
def lineVectors : C(ProjectiveCompletion ℂ, OrbitSpace (⊤ : Subgroup (Unit → ℂˣ))
    (NonzeroVector (SubspaceFamily tautologicalLine))) :=
  (CharacterFrame.orbitSpaceLift (MonoidHom.id _) ofCone ofCone_smul).comp (lineOrbit ℂ)

end TautologicalLine

open TautologicalLine

/-- **The first Chern class of the tautological line bundle** over the projective line is minus the
class of a point. -/
theorem isChernClasses_tautologicalLine_iff {ω : ComplexCohomology (ProjectiveCompletion ℂ)}
    (hω : ProjectiveCompletion.IsInfinityClass ω)
    {c : ℕ → ComplexCohomology (ProjectiveCompletion ℂ)} :
    IsChernClasses (SubspaceFamily.proj tautologicalLine) 1 c ↔
      c 0 = 1 ∧ c 1 = -ω ∧ ∀ j, 1 < j → c j = 0 := by
  let F := vectorFrame (SubspaceFamily.coordinate_smul (E := tautologicalLine))
    SubspaceFamily.zero_smul_eq_of_coordinate
  rw [isInfinityClass_unique (isOpen_ne_fun (continuous_const_smul _) continuous_id)
    (vectorFrame id_smul zero_smul_eq_of_id) hω
      (isInfinityClass_hyperplaneClass (coneFrame id_smul zero_smul_eq_of_id))]
  refine isChernClasses_line_iff (coneFrame SubspaceFamily.coordinate_smul
    SubspaceFamily.zero_smul_eq_of_coordinate) F SubspaceFamily.isOpen_nonzero (fun _ _ => rfl)
    isComplexOrbibundle_tautologicalLine (z := SubspaceFamily.zero _) (fun x => ?_)
    (s := lineVectors) ?_
      (map_hyperplaneClass _ F toCone (fun _ _ => rfl) fun x => ?_)
  · exact Subtype.ext (Prod.ext rfl (zero_smul ℂ (SubspaceFamily.vector x)).symm)
  · ext b
    obtain ⟨w, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion ℂ).surjective b
    exact congrArg (fun z => orbitProj (p := SubspaceFamily.proj tautologicalLine) (fun _ _ => rfl)
      (CharacterFrame.orbitSpaceLift _ ofCone ofCone_smul z)) (lineOrbit_toCompletion ℂ w)
  · exact (toCompletion_toCone x).symm

end FurtherNotions.ChernClass
