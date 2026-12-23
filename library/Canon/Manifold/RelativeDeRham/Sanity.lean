import Canon.Manifold.RelativeDeRham
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.IntervalForms

/-!
# Tests for `Manifold.relativeDeRhamCohomology`

With nothing prescribed the relative cohomology is the de Rham cohomology.  The forms with
vanishing pull-back on an open part form a complex, and they are the forms with `ι^* η = 0` for the
inclusion `ι` of this part.  The interval has no cohomology relative to one end point; relative to
both it has the line of the class of `dt` in degree one, and relative to nothing the line of the
constants in degree zero.

Relative to a nonempty part the cohomology of degree zero of a connected manifold vanishes.  A point
prescribes nothing on forms of positive degree, since only the pull-back has to vanish.  The line
relative to two points has a nonzero class of degree one, although the line has none.  A manifold
relative to the whole of itself has no forms and no cohomology, in any degree.
-/

noncomputable section

namespace Manifold.RelativeDeRhamSanity

open Set TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  (j : C^∞⟮J, N; I, M⟯)

/-! ### Nothing prescribed -/

/-- With nothing prescribed, the forms are all the smooth forms. -/
theorem relativeForms_empty (j : N → M) (q : ℕ) :
    relativeForms I M J j ∅ q = smoothForms I M q := by
  ext η
  exact ⟨fun h => h.1, fun h => ⟨h, fun y hy => absurd hy (notMem_empty y)⟩⟩

/-- The closed relative forms with nothing prescribed are the closed forms. -/
def closedEquiv (q : ℕ) :
    LinearMap.ker (relativeExtDerivLinear I M J j (⊥ : Opens N) q) ≃ₗ[ℝ]
      LinearMap.ker (extDerivLinear I M q) where
  toFun η := ⟨⟨η.1.1, η.1.2.1⟩, LinearMap.mem_ker.2 (LinearMap.mem_ker.1 η.2)⟩
  invFun η := ⟨⟨η.1.1, η.1.2, fun y hy => absurd hy (notMem_empty y)⟩,
    LinearMap.mem_ker.2 (LinearMap.mem_ker.1 η.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The relative exact forms with nothing prescribed are the exact forms. -/
theorem relativeExactForms_empty (j : N → M) (q : ℕ) :
    relativeExactForms I M J j ∅ q = exactForms I M q := by
  cases q with
  | zero => rfl
  | succ q =>
    ext η
    constructor
    · rintro ⟨ζ, rfl⟩
      exact ⟨⟨ζ.1, ζ.2.1⟩, rfl⟩
    · rintro ⟨ζ, rfl⟩
      exact ⟨⟨ζ.1, ζ.2, fun y hy => absurd hy (notMem_empty y)⟩, rfl⟩

/-- **With nothing prescribed the relative cohomology is the de Rham cohomology.** -/
def equivDeRhamCohomology (q : ℕ) :
    relativeDeRhamCohomology I M J j ⊥ q ≃ₗ[ℝ] deRhamCohomology I M q :=
  Submodule.Quotient.equiv _ _ (closedEquiv I M J j q) <| by
    ext η
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      exact (relativeExactForms_empty I M J j q).le hζ
    · intro hη
      exact ⟨(closedEquiv I M J j q).symm η, (relativeExactForms_empty I M J j q).ge hη,
        (closedEquiv I M J j q).apply_symm_apply η⟩

/-! ### The complex -/

variable {I M J j} in
/-- **The forms with vanishing pull-back on an open part form a complex.** -/
theorem extDeriv_mem_relativeForms [IsManifold J ∞ N] {s : Opens N} {q : ℕ}
    {η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (hη : η ∈ relativeForms I M J j s q) :
    extDeriv I η ∈ relativeForms I M J j s (q + 1) := by
  refine ⟨hη.1.extDeriv, fun y hy => ?_⟩
  rw [← extDeriv_pullback hη.1 j.contMDiff,
    extDeriv_congr_of_eqOn (η' := 0) s.isOpen (fun z hz => hη.2 z hz) hy]
  exact congrFun (map_zero (extDerivLinear J N q)) y

/-- **The forms are those with `ι^* η = 0` for the inclusion `ι` of the part.** -/
theorem relativeForms_restrict (s : Opens N) (q : ℕ) :
    relativeForms I M J (fun y : s => j y) univ q = relativeForms I M J j s q := by
  have hp (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (y : s) :
      pullback J I (fun y : s => j y) η y = pullback J I j η y :=
    (congrFun (pullback_comp (j.contMDiff.mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) η) y).trans
      (pullback_subtypeVal_apply s _ y)
  ext η
  exact ⟨fun h => ⟨h.1, fun y hy => (hp η ⟨y, hy⟩).symm.trans (h.2 ⟨y, hy⟩ (mem_univ _))⟩,
    fun h => ⟨h.1, fun y _ => (hp η y).trans (h.2 y y.2)⟩⟩

/-! ### The interval -/

/-- **The interval has no cohomology relative to one of its end points.** -/
theorem subsingleton_interval_one_end (q : ℕ) :
    Subsingleton (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap
      (IntervalForms.part (range Sum.inl)) q) := by
  rcases q with _ | _ | q
  · exact IntervalForms.subsingleton_cohomology_zero ⟨_, 0, rfl⟩
  · refine IntervalForms.subsingleton_cohomology_one fun h => ?_
    obtain ⟨x, hx⟩ := h.ge (mem_univ (Sum.inr 0))
    exact Sum.inl_ne_inr hx
  · exact IntervalForms.subsingleton_cohomology_of_two_le (by omega)

/-- **Relative to both end points the interval has a line in degree one**, spanned by the class of
`dt`. -/
theorem finrank_interval_both_ends :
    Module.finrank ℝ (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap
      ⊤ 1) = 1 :=
  ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _ _)
    (IntervalForms.bijective_smul_classDt rfl)).finrank_eq).symm.trans (Module.finrank_self ℝ)

/-- Relative to nothing the interval has the line of the constants in degree zero. -/
theorem finrank_interval_no_end :
    Module.finrank ℝ (relativeDeRhamCohomology (𝓡∂ 1) unitInterval (𝓡 0) IntervalForms.endsMap
      ⊥ 0) = 1 :=
  ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _ _)
    (IntervalForms.bijective_smul_classOne rfl)).finrank_eq).symm.trans (Module.finrank_self ℝ)

/-! ### Degree zero -/

/-- A connected manifold has no cohomology of degree zero relative to a nonempty part. -/
theorem subsingleton_zero [PreconnectedSpace M] {s : Opens N} (hs : (s : Set N).Nonempty) :
    Subsingleton (relativeDeRhamCohomology I M J j s 0) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨η', rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have key : ∀ ζ : LinearMap.ker (relativeExtDerivLinear I M J j s 0), ζ.1.1 = 0 := by
    intro ζ
    obtain ⟨y, hy⟩ := hs
    funext x
    ext v
    have h0 : ζ.1.1 (j y) ![] = 0 := by
      have h := congrArg (fun a : TangentSpace J y [⋀^Fin 0]→L[ℝ] ℝ => a ![]) (ζ.1.2.2 y hy)
      rw [pullback_apply] at h
      rw [Subsingleton.elim (fun i : Fin 0 => mfderiv J I j y (![] i))
        (![] : Fin 0 → TangentSpace I (j y))] at h
      exact h
    rw [Subsingleton.elim v ![],
      eq_of_extDeriv_eq_zero ζ.1.2.1 (LinearMap.mem_ker.1 ζ.2) x (j y), h0]
    rfl
  exact congrArg _ (Subtype.ext (Subtype.ext ((key η).trans (key η').symm)))

/-! ### Relative to the whole manifold -/

/-- Relative to the whole manifold every form vanishes: the condition is on forms of every
degree. -/
theorem relativeForms_self (q : ℕ) : relativeForms I M I id univ q = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun η hη => funext fun x => ?_
  ext v
  have h := congrArg (fun a : TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ => a v) (hη.2 x (mem_univ x))
  simpa [pullback_apply, mfderiv_id] using h

/-- Relative to the whole line no form of degree one is left. -/
theorem relativeForms_self_line : relativeForms 𝓘(ℝ, ℝ) ℝ 𝓘(ℝ, ℝ) id Set.univ 1 = ⊥ :=
  relativeForms_self 𝓘(ℝ, ℝ) ℝ 1

/-- A manifold has no cohomology relative to the whole of itself. -/
theorem subsingleton_self (q : ℕ) :
    Subsingleton (relativeDeRhamCohomology I M I ContMDiffMap.id ⊤ q) := by
  have : Subsingleton (LinearMap.ker (relativeExtDerivLinear I M I
      (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) (⊤ : Opens M) q)) :=
    subsingleton_of_forall_eq 0 fun η => Subtype.ext (Subtype.ext
      ((Submodule.eq_bot_iff _).1 (relativeForms_self I M q) _ η.1.2))
  exact (Submodule.mkQ_surjective _).subsingleton

/-! ### Points -/

/-- A point prescribes nothing on forms of positive degree: only the pull-back has to vanish. -/
theorem relativeForms_point {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] (p : EuclideanSpace ℝ (Fin 0) → M')
    (s : Set (EuclideanSpace ℝ (Fin 0))) (q : ℕ) :
    relativeForms I M' (𝓡 0) p s (q + 1) = smoothForms I M' (q + 1) := by
  ext η
  refine ⟨fun h => h.1, fun h => ⟨h, fun y _ => ?_⟩⟩
  ext v
  rw [pullback_apply]
  refine (η (p y)).toContinuousMultilinearMap.map_coord_zero (0 : Fin (q + 1)) ?_
  have hv : v 0 = 0 := @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance (v 0) 0
  rw [hv]
  exact map_zero _

/-- A point of the line prescribes nothing on forms of positive degree. -/
theorem relativeForms_point_line :
    ∀ (q : ℕ), relativeForms 𝓘(ℝ, ℝ) ℝ (𝓡 0) (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ))
      Set.univ (q + 1) = smoothForms 𝓘(ℝ, ℝ) ℝ (q + 1) :=
  relativeForms_point 𝓘(ℝ, ℝ) _ _

/-! ### The line relative to two points -/

/-- The two marked points `0` and `1` of the line. -/
def twoPoints : C^∞⟮𝓡 0, EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0); 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨Sum.elim (fun _ => 0) (fun _ => 1), contMDiff_const.sumElim contMDiff_const⟩

/-- The coordinate function of the line, as a form of degree zero. -/
def coordinate : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 0]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) x) (Fin 0) x

theorem isSmoothForm_coordinate : IsSmoothForm 𝓘(ℝ, ℝ) coordinate :=
  (isSmoothForm_constOfIsEmpty_iff fun x : ℝ => x).mpr contMDiff_id

theorem pullback_coordinate_deriv (y : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :
    pullback (𝓡 0) 𝓘(ℝ, ℝ) twoPoints (extDeriv 𝓘(ℝ, ℝ) coordinate) y = 0 := by
  ext v
  rw [pullback_apply]
  refine (extDeriv 𝓘(ℝ, ℝ) coordinate (twoPoints y)).toContinuousMultilinearMap.map_coord_zero
    (0 : Fin 1) ?_
  have hv : v 0 = 0 := @Subsingleton.elim (EuclideanSpace ℝ (Fin 0)) inferInstance (v 0) 0
  rw [hv]
  exact map_zero _

/-- The differential of the coordinate is a closed form relative to the two points. -/
def coordinateClass :
    LinearMap.ker (relativeExtDerivLinear 𝓘(ℝ, ℝ) ℝ (𝓡 0) twoPoints Set.univ 1) :=
  ⟨⟨extDeriv 𝓘(ℝ, ℝ) coordinate, isSmoothForm_coordinate.extDeriv,
    fun y _ => pullback_coordinate_deriv y⟩,
    LinearMap.mem_ker.2 (extDeriv_extDeriv isSmoothForm_coordinate)⟩

/-- **The line relative to two points has a nonzero class of degree one.** -/
theorem coordinateClass_ne_zero :
    relativeClass 𝓘(ℝ, ℝ) ℝ (𝓡 0) twoPoints ⊤ 1 coordinateClass ≠ 0 := by
  intro h
  obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have hζ' : extDeriv 𝓘(ℝ, ℝ) ζ.1 = extDeriv 𝓘(ℝ, ℝ) coordinate := hζ
  have hd : extDeriv 𝓘(ℝ, ℝ) (ζ.1 + (-1 : ℝ) • coordinate) = 0 := by
    rw [extDeriv_add ζ.2.1 (isSmoothForm_coordinate.const_smul _), extDeriv_smul, hζ',
      neg_one_smul, add_neg_cancel]
  have hconst := eq_of_extDeriv_eq_zero (ζ.2.1.add (isSmoothForm_coordinate.const_smul (-1))) hd
    (0 : ℝ) (1 : ℝ)
  have hend : ∀ y, ζ.1 (twoPoints y) ![] = 0 := by
    intro y
    have h0 := congrArg
      (fun a : TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ => a ![]) (ζ.2.2 y (Set.mem_univ y))
    rw [pullback_apply] at h0
    rw [Subsingleton.elim (fun i : Fin 0 => mfderiv (𝓡 0) 𝓘(ℝ, ℝ) twoPoints y (![] i))
      (![] : Fin 0 → TangentSpace 𝓘(ℝ, ℝ) (twoPoints y))] at h0
    exact h0
  have h0 : ζ.1 (0 : ℝ) ![] = 0 := hend (Sum.inl 0)
  have h1 : ζ.1 (1 : ℝ) ![] = 0 := hend (Sum.inr 0)
  simp [coordinate, h0, h1] at hconst

/-- The line relative to two points has nonzero cohomology of degree one, although the line
has none. -/
theorem not_subsingleton_one_twoPoints :
    ¬ Subsingleton (relativeDeRhamCohomology 𝓘(ℝ, ℝ) ℝ (𝓡 0)
      ⟨Sum.elim (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : ℝ))
        (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ)), contMDiff_const.sumElim contMDiff_const⟩
      ⊤ 1) :=
  fun h => coordinateClass_ne_zero (@Subsingleton.elim _ h _ _)

/-- The same form is exact on the line, with nothing prescribed. -/
theorem coordinateDeriv_exact :
    extDeriv 𝓘(ℝ, ℝ) coordinate ∈ exactForms 𝓘(ℝ, ℝ) ℝ 1 :=
  ⟨⟨coordinate, isSmoothForm_coordinate⟩, rfl⟩

end Manifold.RelativeDeRhamSanity

end
