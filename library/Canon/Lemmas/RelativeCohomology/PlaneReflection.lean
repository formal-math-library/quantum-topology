/-
The reflection of the plane on the classes of degree two relative to the complement of the origin.
-/
import Canon.Lemmas.RelativeCohomology.OrientationInvariance
import Canon.Lemmas.RelativeCohomology.TripleExact

/-!
# The reflection of the plane

The module `H²(ℝ², ℝ² ∖ 0; R)` is free of rank one and the reflection `(x, y) ↦ (x, -y)` acts on
it as `-1`.  The proof uses the plane slit along the positive axis, a subset `T` of the punctured
plane `S` that the reflection keeps: the cohomology of `(ℝ², T)` vanishes, so the connecting
homomorphism `H¹(S, T) → H²(ℝ², S)` is bijective, and by excision `H¹(S, T)` is the cohomology
of the vertical line through `(1, 0)` relative to its other points.

* `AlgebraicTopology.relativeCohomology.planeReflection`: the reflection, as a continuous map.
* `AlgebraicTopology.relativeCohomology.exists_linearEquiv_planeReflection`: the statement.
-/

open Set Topology

namespace AlgebraicTopology.relativeCohomology

variable (R : Type) [CommRing R]

/-- The negation of the line acts on `H¹(ℝ, ℝ ∖ 0; R)` as `-1`. -/
theorem map_negLine_eq_neg (c : relativeCohomology R ℝ R ({0}ᶜ : Set ℝ) 1) :
    map R R 1 negLine mapsTo_negLine c = -c := by
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_lineGenerator R c
  rw [map_smul, map_negLine_lineGenerator, smul_neg]

/-- The reflection `(x, y) ↦ (x, -y)` of the plane, as a continuous map. -/
def planeReflection : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (p.1, -p.2), by fun_prop⟩

/-- The reflection maps the punctured plane into itself. -/
theorem mapsTo_planeReflection :
    MapsTo planeReflection ({0}ᶜ : Set (ℝ × ℝ)) ({0}ᶜ : Set (ℝ × ℝ)) := fun p hp h => hp <| by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h)
  exact Prod.ext h1 (neg_eq_zero.1 h2)

/-- The plane slit along the closed positive half of the first axis. -/
def slitPlane : Set (ℝ × ℝ) := {p | p.2 ≠ 0 ∨ p.1 < 0}

/-- The slit plane lies in the punctured plane. -/
theorem slitPlane_subset : slitPlane ⊆ ({0}ᶜ : Set (ℝ × ℝ)) := by
  rintro p hp h
  rw [mem_singleton_iff] at h
  subst h
  rcases hp with h | h
  · exact h rfl
  · exact lt_irrefl (0 : ℝ) h

/-- The cohomology of the plane relative to the slit plane vanishes. -/
theorem subsingleton_slitPlane (k : ℕ) :
    Subsingleton (relativeCohomology R (ℝ × ℝ) R slitPlane k) := by
  refine subsingleton_of_homotopy R R k
    ⟨fun p => ((1 - (p.1 : ℝ)) * p.2.1 - p.1, (1 - (p.1 : ℝ)) * p.2.2), by fun_prop⟩
    (fun x => by simp) (fun t x hx => ?_) (fun x => Or.inr (by simp))
  rcases eq_or_lt_of_le (t.2.2 : (t : ℝ) ≤ 1) with ht | ht
  · refine Or.inr ?_
    change (1 - (t : ℝ)) * x.1 - t < 0
    rw [ht]
    norm_num
  · rcases hx with hx | hx
    · exact Or.inl (mul_ne_zero (sub_pos.2 ht).ne' hx)
    · exact Or.inr (sub_neg.2 ((mul_neg_of_pos_of_neg (sub_pos.2 ht) hx).trans_le t.2.1))

/-- The vertical line through `(1, 0)`, as a map to the punctured plane. -/
def verticalLine : C(ℝ, ↥({0}ᶜ : Set (ℝ × ℝ))) :=
  ⟨fun y => ⟨(1, y), fun h => one_ne_zero (congrArg Prod.fst (mem_singleton_iff.1 h))⟩,
    by fun_prop⟩

/-- The vertical line maps its points other than `(1, 0)` into the slit plane. -/
theorem mapsTo_verticalLine :
    MapsTo verticalLine ({0}ᶜ : Set ℝ) (Subtype.val ⁻¹' slitPlane) :=
  fun _ hy => Or.inl hy

/-- **Excision and a deformation of the half-plane.**  Restriction to the vertical line is a
bijection `H^n(ℝ² ∖ 0, T) → H^n(ℝ, ℝ ∖ 0)`, for the slit plane `T`. -/
theorem bijective_map_verticalLine (n : ℕ) :
    Function.Bijective (map R R n verticalLine mapsTo_verticalLine) := by
  let ι : C(↥{p : ℝ × ℝ | 0 < p.1}, ↥({0}ᶜ : Set (ℝ × ℝ))) :=
    ⟨fun p => ⟨p.1, fun h => lt_irrefl (0 : ℝ)
      (by simpa [mem_singleton_iff.1 h] using (show 0 < p.1.1 from p.2))⟩, by fun_prop⟩
  have hι : IsEmbedding ι :=
    IsEmbedding.subtypeVal.codRestrict ({0}ᶜ : Set (ℝ × ℝ)) fun p => (ι p).2
  have hrange : range ι = {q | 0 < q.1.1} := by
    ext q
    exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2, fun hq => ⟨⟨q.1, hq⟩, Subtype.ext rfl⟩⟩
  have ho : IsOpen slitPlane :=
    (isOpen_ne_fun continuous_snd continuous_const).union
      (isOpen_lt continuous_fst continuous_const)
  have hcover : interior (range ι) ∪
      interior (Subtype.val ⁻¹' slitPlane : Set ↥({0}ᶜ : Set (ℝ × ℝ))) = univ := by
    have ho' : IsOpen {q : ↥({0}ᶜ : Set (ℝ × ℝ)) | 0 < q.1.1} :=
      isOpen_lt continuous_const (by fun_prop)
    rw [hrange, ho'.interior_eq, (ho.preimage continuous_subtype_val).interior_eq]
    refine eq_univ_of_forall fun q => ?_
    by_cases h2 : q.1.2 = 0
    · rcases lt_trichotomy q.1.1 0 with h1 | h1 | h1
      · exact Or.inr (Or.inr h1)
      · exact absurd (Prod.ext h1 h2) q.2
      · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  have hm : MapsTo ι (ι ⁻¹' (Subtype.val ⁻¹' slitPlane)) (Subtype.val ⁻¹' slitPlane) :=
    fun _ hx => hx
  let i : C(ℝ, ↥{p : ℝ × ℝ | 0 < p.1}) :=
    ⟨fun y => ⟨(1, y), show (0 : ℝ) < 1 from one_pos⟩, by fun_prop⟩
  let q : C(↥{p : ℝ × ℝ | 0 < p.1}, ℝ) := ⟨fun p => p.1.2, by fun_prop⟩
  have hi : MapsTo i ({0}ᶜ : Set ℝ) (ι ⁻¹' (Subtype.val ⁻¹' slitPlane)) :=
    fun _ hy => Or.inl hy
  have hq : MapsTo q (ι ⁻¹' (Subtype.val ⁻¹' slitPlane)) ({0}ᶜ : Set ℝ) := fun p hp =>
    (hp : p.1.2 ≠ 0 ∨ p.1.1 < 0).resolve_right (not_lt.2 (le_of_lt p.2))
  have hib : Function.Bijective (map R R n i hi) := by
    refine bijective_map_of_homotopyEquiv R R n i q hi hq ?_ ?_
    · exact ContinuousMap.HomotopicWith.refl _ fun _ hx => hx
    · have hpos : ∀ p : unitInterval × ↥{p : ℝ × ℝ | 0 < p.1},
          0 < (1 - (p.1 : ℝ)) + (p.1 : ℝ) * p.2.1.1 := fun p => by
        rcases (p.1.2.1 : (0 : ℝ) ≤ p.1).eq_or_lt with h | h
        · rw [← h]
          norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.1.2.2) (mul_pos h p.2.2)
      exact ⟨{ toFun := fun p => ⟨((1 - (p.1 : ℝ)) + (p.1 : ℝ) * p.2.1.1, p.2.1.2), hpos p⟩
               continuous_toFun := Continuous.subtype_mk
                 (f := fun p : unitInterval × ↥{p : ℝ × ℝ | 0 < p.1} =>
                   ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * p.2.1.1, p.2.1.2)) (by fun_prop) hpos
               map_zero_left := fun p => Subtype.ext (by simp [i, q])
               map_one_left := fun p => Subtype.ext (by simp)
               prop' := fun t p hp => Or.inl ((hq hp) : p.1.2 ≠ 0) }⟩
  have h := hib.comp (bijective_map_excision R R ι hι _ hcover n hm)
  have he : ⇑(map R R n verticalLine mapsTo_verticalLine) =
      ⇑(map R R n i hi) ∘ ⇑(map R R n ι hm) := funext fun c =>
    (map_map R R n ι i hm hi c mapsTo_verticalLine).symm
  rwa [he]

/-- **The reflection of the plane reverses the classes of degree `2`.**  `H²(ℝ², ℝ² ∖ 0; R)` is
isomorphic to `R` by an isomorphism that turns the pull-back along `(x, y) ↦ (x, -y)` into the
multiplication by `-1`. -/
theorem exists_linearEquiv_planeReflection :
    ∃ e : relativeCohomology R (ℝ × ℝ) R ({0}ᶜ : Set (ℝ × ℝ)) 2 ≃ₗ[R] R,
      ∀ c, e (map R R 2 planeReflection mapsTo_planeReflection c) = -e c := by
  let r : C(↥({0}ᶜ : Set (ℝ × ℝ)), ↥({0}ᶜ : Set (ℝ × ℝ))) :=
    ⟨fun p => ⟨planeReflection p.1, mapsTo_planeReflection p.2⟩,
      (planeReflection.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hr : MapsTo r (Subtype.val ⁻¹' slitPlane) (Subtype.val ⁻¹' slitPlane) := fun p hp =>
    (hp : p.1.2 ≠ 0 ∨ p.1.1 < 0).imp_left neg_ne_zero.2
  let δ := LinearEquiv.ofBijective _ (bijective_connecting_of_subsingleton (R := R) (A := R)
    slitPlane_subset (subsingleton_slitPlane R) 1)
  let κ := LinearEquiv.ofBijective _ (bijective_map_verticalLine R 1)
  let g : R ≃ₗ[R] relativeCohomology R ℝ R ({0}ᶜ : Set ℝ) 1 :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ (lineGenerator R))
      ⟨fun a b hab => (existsUnique_eq_smul_lineGenerator R (a • lineGenerator R)).unique rfl hab,
        fun c => (existsUnique_eq_smul_lineGenerator R c).exists.imp fun _ h => h.symm⟩
  refine ⟨δ.symm.trans (κ.trans g.symm), fun c => ?_⟩
  obtain ⟨a, rfl⟩ := δ.surjective c
  have h1 : map R R 2 planeReflection mapsTo_planeReflection (δ a) = δ (map R R 1 r hr a) :=
    map_connecting R R planeReflection mapsTo_planeReflection r (fun _ => rfl) hr 1 a
  have h2 : κ (map R R 1 r hr a) = -κ a := by
    have hc : MapsTo (r.comp verticalLine) ({0}ᶜ : Set ℝ) (Subtype.val ⁻¹' slitPlane) :=
      hr.comp mapsTo_verticalLine
    change map R R 1 verticalLine mapsTo_verticalLine (map R R 1 r hr a) =
      -map R R 1 verticalLine mapsTo_verticalLine a
    rw [map_map R R 1 r verticalLine hr mapsTo_verticalLine a hc,
      ← map_negLine_eq_neg R (map R R 1 verticalLine mapsTo_verticalLine a),
      map_map R R 1 verticalLine negLine mapsTo_verticalLine mapsTo_negLine a
        (mapsTo_verticalLine.comp mapsTo_negLine)]
    rfl
  rw [h1]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, h2, map_neg]

end AlgebraicTopology.relativeCohomology
