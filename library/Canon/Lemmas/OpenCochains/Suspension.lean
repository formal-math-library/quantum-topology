/-
The suspension isomorphism of a product with the line, on cochains.
-/
import Canon.Lemmas.OpenCochains.CupHom
import Canon.Lemmas.RelativeCohomology.StepGenerator

/-!
# The product with the line

For a space `X`, the map `φ ↦ p^* φ ⌣ η` from the cochains of `X` to the cochains of `X × ℝ`
vanishing on the points with a non-zero second coordinate, `η` the coboundary of the step cochain
of that coordinate, has an exact cone: it is the suspension isomorphism
`H^n(X) ≅ H^(n + 1)(X × ℝ, X × (ℝ ∖ 0))`.

## Main results

* `OpenCochains.isExactAt_cone_suspension`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

/-- The points of `X × ℝ` with non-zero second coordinate. -/
def offZero : Set (X × ℝ) := Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)

/-- The points of `X × ℝ` with negative second coordinate. -/
def negSide : Set (X × ℝ) := Prod.snd ⁻¹' Iio 0

/-- The points of `X × ℝ` with positive second coordinate. -/
def posSide : Set (X × ℝ) := Prod.snd ⁻¹' Ioi 0

/-- The first projection of `X × ℝ`. -/
def lineProj : C(X × ℝ, X) := ⟨Prod.fst, continuous_fst⟩

/-- The section `x ↦ (x, 1)`. -/
def lineSection : C(X, X × ℝ) := ⟨fun x => (x, 1), by fun_prop⟩

/-- The step cochain of the second coordinate. -/
noncomputable def lineStep : singularCochain (X × ℝ) R 0 :=
  stepCochain R (Prod.snd : X × ℝ → ℝ)

/-- The coboundary of the step cochain of the second coordinate, a cocycle of
`(X × ℝ, X × (ℝ ∖ 0))`. -/
noncomputable def lineCocycle : relativeCocycles R (X × ℝ) R (offZero X) 1 :=
  ⟨singularCoboundary R (X × ℝ) R 0 (lineStep R X),
    singularCoboundary_stepCochain_mem R continuous_snd fun _ hx => hx⟩

variable {R X}

omit [TopologicalSpace X] in
/-- The two open sides make up the complement of the zero level. -/
theorem posSide_union_negSide : posSide X ∪ negSide X = offZero X :=
  Set.ext fun _ => ⟨fun h => h.elim (fun h => ne_of_gt h) fun h => ne_of_lt h,
    fun h => (lt_or_gt_of_ne h).elim Or.inr Or.inl⟩

omit [TopologicalSpace X] in
/-- The negative side misses the zero level. -/
theorem negSide_subset_offZero : negSide X ⊆ offZero X := fun _ hx => ne_of_lt hx

/-- The cohomology relative to the negative side vanishes: a cocycle is a coboundary. -/
theorem exists_coboundary_of_negSide {n : ℕ} {c : singularCochain (X × ℝ) R (n + 1)}
    (hc : c ∈ relativeCochains R (X × ℝ) R (negSide X) (n + 1))
    (hd : singularCoboundary R (X × ℝ) R (n + 1) c = 0) :
    ∃ e ∈ relativeCochains R (X × ℝ) R (negSide X) n, singularCoboundary R (X × ℝ) R n e = c := by
  have : Subsingleton (relativeCohomology R (X × ℝ) R (negSide X) (n + 1)) :=
    relativeCohomology.subsingleton_prod_snd_Iio R X (n + 1)
  exact mem_relativeCoboundaries_succ_iff.1 (mem_relativeCoboundaries_of_subsingleton ⟨hc, hd⟩)

/-- A cocycle of degree `0` vanishing on the negative side is zero. -/
theorem eq_zero_of_negSide {c : singularCochain (X × ℝ) R 0}
    (hc : c ∈ relativeCochains R (X × ℝ) R (negSide X) 0)
    (hd : singularCoboundary R (X × ℝ) R 0 c = 0) : c = 0 := by
  have : Subsingleton (relativeCohomology R (X × ℝ) R (negSide X) 0) :=
    relativeCohomology.subsingleton_prod_snd_Iio R X 0
  exact mem_relativeCoboundaries_zero_iff.1 (mem_relativeCoboundaries_of_subsingleton ⟨hc, hd⟩)

/-- The product of a pulled back cochain with the step cochain. -/
noncomputable def stepProduct {n : ℕ} (a : singularCochain X R n) : singularCochain (X × ℝ) R n :=
  cochainCupAux (LinearMap.mul R R) n 0 n (singularCochainMap R R n (lineProj X) a) (lineStep R X)

/-- The product with the step cochain vanishes on the negative side. -/
theorem stepProduct_mem {n : ℕ} (a : singularCochain X R n) :
    stepProduct a ∈ relativeCochains R (X × ℝ) R (negSide X) n := by
  refine mem_relativeCochains_iff_isVanishingOn.2 ?_
  refine IsVanishingOn.cochainCupAux_right (LinearMap.mul R R) n n _ fun σ hσ => ?_
  obtain ⟨p, rfl⟩ := SingularSimplex.exists_vertexAt σ
  have hp : p.2 < 0 := by
    have h := hσ default
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h
    exact h
  rw [lineStep, stepCochain_vertexAt, if_neg (not_lt.2 hp.le)]

/-- The coboundary of the product with the step cochain, for a cocycle. -/
theorem singularCoboundary_stepProduct {n : ℕ} {a : singularCochain X R n}
    (ha : singularCoboundary R X R n a = 0) :
    singularCoboundary R (X × ℝ) R n (stepProduct a) =
      (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
        (singularCochainMap R R n (lineProj X) a) (lineCocycle R X).1 := by
  change singularCoboundary R (X × ℝ) R (n + 0)
    (cochainCupAux (LinearMap.mul R R) n 0 (n + 0) (singularCochainMap R R n (lineProj X) a)
      (lineStep R X)) = _
  rw [singularCoboundary_cochainCupAux, ← singularCochainMap_singularCoboundary, ha, map_zero,
    map_zero, LinearMap.zero_apply, zero_add]
  rfl

/-- On the positive side the product with the step cochain restricts to the cochain. -/
theorem singularCochainMap_stepProduct {n : ℕ} (a : singularCochain X R n) :
    singularCochainMap R R n (lineSection X) (stepProduct a) = a := by
  have h1 : singularCochainMap R R n (lineSection X) (singularCochainMap R R n (lineProj X) a) =
      a := by
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
    exact LinearMap.congr_fun (singularCochainMap_id R (X := X) (A := R) n) a
  have h2 : singularCochainMap R R 0 (lineSection X) (lineStep R X) = fun _ => 1 := by
    rw [lineStep, singularCochainMap_stepCochain]
    exact funext fun _ => if_pos one_pos
  calc singularCochainMap R R n (lineSection X) (stepProduct a)
      = cochainCup (LinearMap.mul R R) n 0
          (singularCochainMap R R n (lineSection X) (singularCochainMap R R n (lineProj X) a))
          (singularCochainMap R R 0 (lineSection X) (lineStep R X)) :=
        singularCochainMap_cochainCup (lineSection X) (LinearMap.mul R R) n 0 _ _
    _ = a := by
        rw [h1, h2]
        exact funext fun s => (cochainCup_const_right _ _ _ _ s).trans (mul_one _)

/-- A cocycle of the positive side that restricts to zero on the section is a coboundary. -/
theorem mem_relativeCoboundaries_posSide {n : ℕ} {z : singularCochain ↥(posSide X) R n}
    (hz : singularCoboundary R ↥(posSide X) R n z = 0)
    (h : singularCochainMap R R n
      (⟨fun x => ⟨(x, 1), show (0 : ℝ) < 1 from one_pos⟩, by fun_prop⟩ : C(X, ↥(posSide X))) z =
        0) :
    z ∈ relativeCoboundaries R ↥(posSide X) R ∅ n := by
  set j : C(X, ↥(posSide X)) := ⟨fun x => ⟨(x, 1), show (0 : ℝ) < 1 from one_pos⟩, by fun_prop⟩
  have hmem : z ∈ relativeCocycles R ↥(posSide X) R ∅ n := ⟨mem_relativeCochains_empty _, hz⟩
  let r : C(↥(posSide X), X) := ⟨fun p => p.1.1, by fun_prop⟩
  have hr : MapsTo r (∅ : Set ↥(posSide X)) (∅ : Set X) := mapsTo_empty _ _
  have hj : MapsTo j (∅ : Set X) (∅ : Set ↥(posSide X)) := mapsTo_empty _ _
  have e := relativeCohomology.map_eq_of_homotopy R R n (f := j.comp r)
    (g := ContinuousMap.id ↥(posSide X)) (hj.comp hr) (mapsTo_empty _ _)
    ⟨fun q => ⟨(q.2.1.1, (1 - (q.1 : ℝ)) + (q.1 : ℝ) * q.2.1.2), by
        rcases (q.1.2.1 : (0 : ℝ) ≤ q.1).eq_or_lt with h | h
        · change (0 : ℝ) < _
          rw [← h]
          norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 q.1.2.2) (mul_pos h q.2.2)⟩, by fun_prop⟩
    (fun p => Subtype.ext (Prod.ext rfl (by simp [j])))
    (fun p => Subtype.ext (Prod.ext rfl (by simp))) (fun _ _ hx => hx.elim)
  have hc := LinearMap.congr_fun e (Submodule.Quotient.mk ⟨z, hmem⟩)
  rw [relativeCohomology.map_id, LinearMap.id_apply,
    relativeCohomology.map_comp R R n j r hj hr, LinearMap.comp_apply] at hc
  have hz0 : relativeCohomology.map R R n j hj (Submodule.Quotient.mk ⟨z, hmem⟩) = 0 := by
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
    change singularCochainMap R R n j z ∈ _
    rw [h]
    exact Submodule.zero_mem _
  rw [hz0, map_zero] at hc
  exact (relativeCohomology.mk_eq_zero_iff _).1 hc.symm

/-- A cochain vanishing on the negative side, a cocycle on both sides and zero on the section, is
up to a coboundary a cochain vanishing on both sides. -/
theorem exists_sub_coboundary_offZero {n : ℕ} {g : singularCochain (X × ℝ) R n}
    (hneg : g ∈ relativeCochains R (X × ℝ) R (negSide X) n)
    (hd : singularCoboundary R (X × ℝ) R n g ∈ relativeCochains R (X × ℝ) R (offZero X) (n + 1))
    (hsec : singularCochainMap R R n (lineSection X) g = 0) :
    ∃ θ, g - singularCoboundaryTo R (X × ℝ) R n θ ∈
      relativeCochains R (X × ℝ) R (offZero X) n := by
  have hP : IsOpen (posSide X) := isOpen_Ioi.preimage continuous_snd
  have hN : IsOpen (negSide X) := isOpen_Iio.preimage continuous_snd
  have hzd : singularCoboundary R ↥(posSide X) R n
      (singularCochainMap R R n (subsetInclusion (posSide X)) g) = 0 := by
    rw [← singularCochainMap_singularCoboundary]
    exact funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1
      ((mem_relativeCochains_iff_isVanishingOn.1 hd).mono
        (posSide_union_negSide (X := X) ▸ subset_union_left)) τ
  obtain ⟨w, -, hw⟩ := mem_relativeCoboundaries_iff.1
    (mem_relativeCoboundaries_posSide hzd (by
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
      exact hsec))
  have hwneg : IsVanishingOn (extendByZero (posSide X) w) (negSide X) := fun σ hσ => by
    unfold extendByZero
    rw [dif_neg]
    exact fun h => lt_asymm (show (0 : ℝ) < _ from h (stdSimplex.vertex 0))
      (show _ < (0 : ℝ) from hσ (stdSimplex.vertex 0))
  have hres : singularCochainMap R R (n - 1) (subsetInclusion (posSide X))
      (extendByZero (posSide X) w) = w := funext fun τ => extendByZero_singularSimplexMap w τ
  set g₁ := g - singularCoboundaryTo R (X × ℝ) R n (extendByZero (posSide X) w) with hg₁
  have h₁ : IsVanishingOn g₁ (negSide X) := (mem_relativeCochains_iff_isVanishingOn.1 hneg).sub
    (mem_relativeCochains_iff_isVanishingOn.1
      (singularCoboundaryTo_mem_relativeCochains n
        (mem_relativeCochains_iff_isVanishingOn.2 hwneg)))
  have h₂ : IsVanishingOn g₁ (posSide X) :=
    (isVanishingOn_iff_comp_singularSimplexMap g₁).2 fun τ => congrFun
      (show singularCochainMap R R n (subsetInclusion (posSide X)) g₁ = 0 by
        rw [hg₁, map_sub, singularCochainMap_singularCoboundaryTo, hres, hw, sub_self]) τ
  have hd₁ : IsVanishingOn (singularCoboundary R (X × ℝ) R n g₁) (posSide X ∪ negSide X) := by
    rw [hg₁, map_sub, singularCoboundary_singularCoboundaryTo, sub_zero, posSide_union_negSide]
    exact mem_relativeCochains_iff_isVanishingOn.1 hd
  cases n with
  | zero =>
    refine ⟨extendByZero (posSide X) w, mem_relativeCochains_iff_isVanishingOn.2 ?_⟩
    rw [← posSide_union_negSide (X := X)]
    exact isVanishingOn_union_of_isVanishingOn_zero (R := R) hP hN g₁ h₂ h₁ hd₁
  | succ m =>
    obtain ⟨ζ, -, -, hζ⟩ :=
      exists_isVanishingOn_sub_coboundary_union (R := R) hP hN g₁ h₂ h₁ hd₁
    refine ⟨(extendByZero (posSide X) w : singularCochain (X × ℝ) R m) + ζ,
      mem_relativeCochains_iff_isVanishingOn.2 ?_⟩
    rw [← posSide_union_negSide (X := X), map_add, ← sub_sub]
    exact hζ

/-- The sign `(-1)^n`, twice, is `1`. -/
theorem neg_one_pow_smul_smul {M : Type} [AddCommGroup M] (n : ℕ) (x : M) :
    (-1 : ℤ) ^ n • (-1 : ℤ) ^ n • x = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Surjectivity of the suspension on cochains. -/
theorem exists_lineProduct_add {n : ℕ} (c : relativeCochains R (X × ℝ) R (offZero X) (n + 1))
    (hd : singularCoboundary R (X × ℝ) R (n + 1) c.1 = 0) :
    ∃ a : singularCochain X R n, singularCoboundary R X R n a = 0 ∧
      ∃ e ∈ relativeCochains R (X × ℝ) R (offZero X) n,
        c.1 = cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
          (singularCochainMap R R n (lineProj X) a) (lineCocycle R X).1 +
          singularCoboundary R (X × ℝ) R n e := by
  obtain ⟨e, he, hec⟩ :=
    exists_coboundary_of_negSide (relativeCochains_le_of_subset negSide_subset_offZero _ c.2) hd
  let a := singularCochainMap R R n (lineSection X) e
  have ha : singularCoboundary R X R n a = 0 := by
    rw [← singularCochainMap_singularCoboundary, hec]
    exact funext fun τ => mem_relativeCochains_iff_forall.1 c.2 _ fun t => one_ne_zero
  have hdg : singularCoboundary R (X × ℝ) R n (e - stepProduct a) = c.1 -
      cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
        (singularCochainMap R R n (lineProj X) ((-1 : ℤ) ^ n • a)) (lineCocycle R X).1 := by
    rw [map_sub, hec, singularCoboundary_stepProduct ha, map_zsmul, map_zsmul,
      LinearMap.smul_apply]
  obtain ⟨θ, hθ⟩ := exists_sub_coboundary_offZero
    (Submodule.sub_mem _ he (stepProduct_mem a))
    (by
      rw [hdg]
      exact Submodule.sub_mem _ c.2 (mem_relativeCochains_iff_isVanishingOn.2
        ((mem_relativeCochains_iff_isVanishingOn.1 (lineCocycle R X).2.1).cochainCupAux_right
          _ n (n + 1) _)))
    (by rw [map_sub, singularCochainMap_stepProduct, sub_self])
  refine ⟨(-1 : ℤ) ^ n • a, by rw [map_zsmul, ha, smul_zero], _, hθ, ?_⟩
  rw [map_sub, singularCoboundary_singularCoboundaryTo, sub_zero, hdg, add_sub_cancel]

/-- Injectivity of the suspension on cochains. -/
theorem mem_coboundaries_of_lineProduct_eq {n : ℕ} {a : singularCochain X R n}
    (ha : singularCoboundary R X R n a = 0) {b : singularCochain (X × ℝ) R n}
    (hb : b ∈ relativeCochains R (X × ℝ) R (offZero X) n)
    (h : cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
      (singularCochainMap R R n (lineProj X) a) (lineCocycle R X).1 =
        singularCoboundary R (X × ℝ) R n b) :
    a ∈ relativeCoboundaries R X R ∅ n := by
  set g := b - (-1 : ℤ) ^ n • stepProduct a with hg
  have hgneg : g ∈ relativeCochains R (X × ℝ) R (negSide X) n :=
    sub_mem (relativeCochains_le_of_subset (negSide_subset_offZero (X := X)) n hb)
      (zsmul_mem (stepProduct_mem a) _)
  have hgd : singularCoboundary R (X × ℝ) R n g = 0 := by
    rw [hg, map_sub, map_zsmul, singularCoboundary_stepProduct ha, neg_one_pow_smul_smul, ← h,
      sub_self]
  have hsec : singularCochainMap R R n (lineSection X) g = -((-1 : ℤ) ^ n • a) := by
    rw [hg, map_sub, map_zsmul, singularCochainMap_stepProduct,
      show singularCochainMap R R n (lineSection X) b = 0 from
        funext fun τ => mem_relativeCochains_iff_forall.1 hb _ fun t => one_ne_zero, zero_sub]
  have hex : singularCochainMap R R n (lineSection X) g ∈ relativeCoboundaries R X R ∅ n := by
    cases n with
    | zero =>
      rw [eq_zero_of_negSide hgneg hgd, map_zero]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨e, -, he⟩ := exists_coboundary_of_negSide hgneg hgd
      exact mem_relativeCoboundaries_succ_iff.2 ⟨singularCochainMap R R m (lineSection X) e,
        mem_relativeCochains_empty _, by rw [← singularCochainMap_singularCoboundary, he]⟩
  rw [hsec, Submodule.neg_mem_iff] at hex
  simpa only [neg_one_pow_smul_smul] using Submodule.smul_of_tower_mem _ ((-1 : ℤ) ^ n) hex

variable (R X)

/-- **Suspension.**  The cone of `φ ↦ p^* φ ⌣ η` from the cochains of `X` to those of
`(X × ℝ, X × (ℝ ∖ 0))` is exact over `X`. -/
theorem isExactAt_cone_suspension (n : ℕ) :
    (CochainSystem.cone (cupHom (lineProj X) (lineCocycle R X))).IsExactAt univ n := by
  have toZero : ∀ {W : Type} [TopologicalSpace W] {f : C(W, X)} {D : Set W} {k : ℕ}
      {x : relativeCochains R W R D k}, x ∈ pairVanish R f D univ k → x.1 = 0 := fun hx => by
    have h := mem_pairVanish_iff.1 hx
    rwa [preimage_univ, isVanishingOn_univ_iff] at h
  have ofZero : ∀ {W : Type} [TopologicalSpace W] {f : C(W, X)} {D : Set W} {k : ℕ}
      {x : relativeCochains R W R D k}, x.1 = 0 → x ∈ pairVanish R f D univ k := fun hx =>
    mem_pairVanish_iff.2 (by rw [preimage_univ, isVanishingOn_univ_iff]; exact hx)
  refine CochainSystem.isExactAt_cone _ univ ?_ ?_ ?_ ?_ n
  · intro b hb
    exact ofZero (eq_zero_of_negSide
      (relativeCochains_le_of_subset negSide_subset_offZero _ b.2) (toZero hb))
  · intro a b ha hb
    exact ofZero (mem_relativeCoboundaries_zero_iff.1
      (mem_coboundaries_of_lineProduct_eq (toZero ha) b.2 (sub_eq_zero.1 (toZero hb))))
  · intro m a b ha hb
    obtain ⟨y, hy, e⟩ := mem_relativeCoboundaries_succ_iff.1
      (mem_coboundaries_of_lineProduct_eq (toZero ha) b.2 (sub_eq_zero.1 (toZero hb)))
    exact ⟨⟨y, hy⟩, ofZero (sub_eq_zero.2 e.symm)⟩
  · intro m c hc
    obtain ⟨a, ha, e, he, h⟩ := exists_lineProduct_add c (toZero hc)
    exact ⟨⟨a, mem_relativeCochains_empty a⟩, ⟨e, he⟩, ofZero ha,
      ofZero (show c.1 - _ - _ = 0 by rw [sub_sub]; exact sub_eq_zero.2 h)⟩

end OpenCochains
