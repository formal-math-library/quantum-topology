/-
The double suspension of a product with the plane, on cochains.
-/
import Canon.Lemmas.OpenCochains.Suspension
import Canon.Lemmas.OpenCochains.Transfer

/-!
# The product with the plane

For a space `X`, let `q` be the projection of `W = (X × ℝ) × ℝ` to `X`, let `D` be the set of the
points of `W` off the zero section, and `η` a cocycle of `(W, D)` that differs from the product of
the coboundaries of the two step cochains by the coboundary of a cochain vanishing where either
coordinate is non-zero.  The cone of `φ ↦ q^* φ ⌣ η` is exact: it is the Thom isomorphism
`H^n(X) ≅ H^(n + 2)(W, D)` of the trivial bundle of rank `2`.

## Main results

* `OpenCochains.isExactAt_cone_plane`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]

/-- The points of `(X × ℝ) × ℝ` with first real coordinate non-zero. -/
def offFirst : Set ((X × ℝ) × ℝ) := lineProj (X × ℝ) ⁻¹' offZero X

/-- The points of `(X × ℝ) × ℝ` off the zero section. -/
def offPlane : Set ((X × ℝ) × ℝ) := offFirst X ∪ offZero (X × ℝ)

/-- The projection of `(X × ℝ) × ℝ` to `X`. -/
def planeProj : C((X × ℝ) × ℝ, X) := (lineProj X).comp (lineProj (X × ℝ))

/-- The product of the coboundaries of the two step cochains. -/
noncomputable def planeProduct : singularCochain ((X × ℝ) × ℝ) R 2 :=
  cochainCupAux (LinearMap.mul R R) 1 1 2
    (singularCochainMap R R 1 (lineProj (X × ℝ)) (lineCocycle R X).1) (lineCocycle R (X × ℝ)).1

variable {R X}

/-- The complement of the zero level is open. -/
theorem isOpen_offZero : IsOpen (offZero X) :=
  isOpen_compl_singleton.preimage continuous_snd

/-- The two parts of the complement of the zero section are open in it. -/
theorem isOpen_preimage_offFirst :
    IsOpen (Subtype.val ⁻¹' offFirst X : Set ↥(offFirst X ∪ offZero (X × ℝ))) :=
  isOpen_preimage_val_of_isOpen (isOpen_offZero.preimage (lineProj (X × ℝ)).continuous) _

/-- The two parts of the complement of the zero section are open in it. -/
theorem isOpen_preimage_offZero_prod :
    IsOpen (Subtype.val ⁻¹' offZero (X × ℝ) : Set ↥(offFirst X ∪ offZero (X × ℝ))) :=
  isOpen_preimage_val_of_isOpen isOpen_offZero _

/-- The iterated product is the product with the product of the two classes. -/
theorem cochainCupAux_planeProduct (n : ℕ) (a : singularCochain X R n) :
    cochainCupAux (LinearMap.mul R R) (n + 1) 1 (n + 2)
        (singularCochainMap R R (n + 1) (lineProj (X × ℝ))
          (cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
            (singularCochainMap R R n (lineProj X) a) (lineCocycle R X).1))
        (lineCocycle R (X × ℝ)).1 =
      cochainCupAux (LinearMap.mul R R) n 2 (n + 2) (singularCochainMap R R n (planeProj X) a)
        (planeProduct R X) := by
  rw [singularCochainMap_cochainCupAux, planeProj, singularCochainMap_comp, LinearMap.comp_apply]
  exact funext fun s => cochainCup_assoc (LinearMap.mul R R) (LinearMap.mul R R)
    (LinearMap.mul R R) (LinearMap.mul R R) mul_assoc n 1 1 _ _ _ s

/-- The product of a pulled back cochain with a cochain vanishing on both parts vanishes on both
parts. -/
theorem cochainCupAux_planeProj_mem {n q N : ℕ} (a : singularCochain X R n)
    {ζ : singularCochain ((X × ℝ) × ℝ) R q}
    (hζ : ζ ∈ relativeCochains R _ R (offFirst X) q ⊓ relativeCochains R _ R (offZero (X × ℝ)) q) :
    cochainCupAux (LinearMap.mul R R) n q N (singularCochainMap R R n (planeProj X) a) ζ ∈
      relativeCochains R _ R (offFirst X) N ⊓ relativeCochains R _ R (offZero (X × ℝ)) N :=
  ⟨mem_relativeCochains_iff_isVanishingOn.2 <| by
      exact (mem_relativeCochains_iff_isVanishingOn.1 hζ.1).cochainCupAux_right
        (LinearMap.mul R R) n N _,
    mem_relativeCochains_iff_isVanishingOn.2 <| by
      exact (mem_relativeCochains_iff_isVanishingOn.1 hζ.2).cochainCupAux_right
        (LinearMap.mul R R) n N _⟩

/-- The coboundary of the product of a pulled back cocycle with a cochain. -/
theorem singularCoboundary_cochainCupAux_planeProj {n : ℕ} {a : singularCochain X R n}
    (ha : singularCoboundary R X R n a = 0) (ζ : singularCochain ((X × ℝ) × ℝ) R 1) :
    singularCoboundary R ((X × ℝ) × ℝ) R (n + 1)
        ((-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
          (singularCochainMap R R n (planeProj X) a) ζ) =
      cochainCupAux (LinearMap.mul R R) n 2 (n + 2) (singularCochainMap R R n (planeProj X) a)
        (singularCoboundary R ((X × ℝ) × ℝ) R 1 ζ) := by
  rw [map_zsmul, singularCoboundary_cochainCupAux, ← singularCochainMap_singularCoboundary, ha,
    map_zero, map_zero, LinearMap.zero_apply, zero_add, neg_one_pow_smul_smul]

/-- The part of `B × ℝ` over a subset of `B`, as a product. -/
def prodOverSubset {B : Type} [TopologicalSpace B] (S : Set B) :
    ↥S × ℝ ≃ₜ ↥(lineProj B ⁻¹' S) where
  toFun p := ⟨(p.1.1, p.2), p.1.2⟩
  invFun p := (⟨p.1.1, p.2⟩, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The cone of the suspension over the first part is exact. -/
theorem isExactAt_cone_suspension_offZero (n : ℕ) :
    (CochainSystem.cone (cupHom (lineProj (X × ℝ)) (lineCocycle R (X × ℝ)))).IsExactAt
      (offZero X) n := by
  refine isExactAt_cupHom_of_restrict _ (isExactAt_cupHom_of_homeomorph
    (h := prodOverSubset (offZero X)) (fun _ => rfl) rfl ?_
    (isExactAt_cone_suspension R ↥(offZero X) n))
  change singularCoboundary R _ R 0 (lineStep R ↥(offZero X)) =
    singularCochainMap R R 1 _ (singularCochainMap R R 1 _
      (singularCoboundary R _ R 0 (lineStep R (X × ℝ))))
  rw [singularCochainMap_singularCoboundary, singularCochainMap_singularCoboundary, lineStep,
    lineStep, singularCochainMap_stepCochain, singularCochainMap_stepCochain]
  rfl

variable (η : relativeCocycles R ((X × ℝ) × ℝ) R (offPlane X) 2)
  {ζ : singularCochain ((X × ℝ) × ℝ) R 1}
  (hζ : ζ ∈ relativeCochains R _ R (offFirst X) 1 ⊓ relativeCochains R _ R (offZero (X × ℝ)) 1)
  (hη : η.1 - planeProduct R X = singularCoboundary R ((X × ℝ) × ℝ) R 1 ζ)

include hζ hη

/-- Injectivity of the double suspension on cochains. -/
theorem mem_coboundaries_of_planeProduct_eq {n : ℕ} {a : singularCochain X R n}
    (ha : singularCoboundary R X R n a = 0) {b : singularCochain ((X × ℝ) × ℝ) R (n + 1)}
    (hb : b ∈ relativeCochains R _ R (offPlane X) (n + 1))
    (h : cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
      (singularCochainMap R R n (planeProj X) a) η.1 =
        singularCoboundary R ((X × ℝ) × ℝ) R (n + 1) b) :
    a ∈ relativeCoboundaries R X R ∅ n := by
  set b' := b - (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
    (singularCochainMap R R n (planeProj X) a) ζ with hb'
  set x := cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
    (singularCochainMap R R n (lineProj X) a) (lineCocycle R X).1 with hx
  have hbb := zsmul_mem (cochainCupAux_planeProj_mem (N := n + 1) a hζ) ((-1 : ℤ) ^ n)
  have hb'' : b' ∈ relativeCochains R _ R (offFirst X) (n + 1) ⊓
      relativeCochains R _ R (offZero (X × ℝ)) (n + 1) :=
    sub_mem ⟨relativeCochains_le_of_subset subset_union_left _ hb,
      relativeCochains_le_of_subset subset_union_right _ hb⟩ hbb
  have hdb : singularCoboundary R ((X × ℝ) × ℝ) R (n + 1) b' =
      cochainCupAux (LinearMap.mul R R) (n + 1) 1 (n + 2)
        (singularCochainMap R R (n + 1) (lineProj (X × ℝ)) x) (lineCocycle R (X × ℝ)).1 := by
    rw [hb', hx, map_sub, singularCoboundary_cochainCupAux_planeProj ha, ← h,
      cochainCupAux_planeProduct, ← map_sub, ← hη, sub_sub_cancel]
  have hxS : IsVanishingOn x (offZero X) :=
    (mem_relativeCochains_iff_isVanishingOn.1 (lineCocycle R X).2.1).cochainCupAux_right
      (LinearMap.mul R R) n (n + 1) _
  have hxd : singularCoboundary R (X × ℝ) R (n + 1) x = 0 := by
    rw [hx, singularCoboundary_cochainCupAux_of_cocycle _ (lineCocycle R X).2.2,
      ← singularCochainMap_singularCoboundary, ha, map_zero, map_zero, LinearMap.zero_apply]
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (cupHom (lineProj (X × ℝ))
      (lineCocycle R (X × ℝ)))).exists_primitive_vanish
    (isExactAt_cone_suspension R (X × ℝ) (n + 1)) (isExactAt_cone_suspension_offZero n)
    (x := (⟨x, mem_relativeCochains_empty x⟩, ⟨b', hb''.2⟩))
    ⟨mem_pairVanish_iff.2 hxS,
      mem_pairVanish_iff.2 (mem_relativeCochains_iff_isVanishingOn.1 hb''.1)⟩
    ⟨mem_pairVanish_univ_iff.2 hxd, mem_pairVanish_univ_iff.2 (sub_eq_zero.2 hdb.symm)⟩
  refine mem_coboundaries_of_lineProduct_eq ha (b := y.1.1) ?_
    (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hyd.1))
  exact mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.1)

/-- Surjectivity of the double suspension on cochains. -/
theorem exists_planeProduct_add {n : ℕ}
    (c : relativeCochains R ((X × ℝ) × ℝ) R (offPlane X) (n + 2))
    (hd : singularCoboundary R ((X × ℝ) × ℝ) R (n + 2) c.1 = 0) :
    ∃ a : singularCochain X R n, singularCoboundary R X R n a = 0 ∧
      ∃ e ∈ relativeCochains R ((X × ℝ) × ℝ) R (offPlane X) (n + 1),
        c.1 = cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
          (singularCochainMap R R n (planeProj X) a) η.1 +
          singularCoboundary R ((X × ℝ) × ℝ) R (n + 1) e := by
  have hc₁ : c.1 ∈ relativeCochains R _ R (offZero (X × ℝ)) (n + 2) :=
    relativeCochains_le_of_subset subset_union_right _ c.2
  have hc₂ : IsVanishingOn c.1 (offFirst X) := mem_relativeCochains_iff_isVanishingOn.1
    (relativeCochains_le_of_subset subset_union_left _ c.2)
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (cupHom (lineProj (X × ℝ))
      (lineCocycle R (X × ℝ)))).exists_primitive_vanish
    (isExactAt_cone_suspension R (X × ℝ) (n + 2)) (isExactAt_cone_suspension_offZero (n + 1))
    (x := (0, ⟨c.1, hc₁⟩)) ⟨Submodule.zero_mem _, mem_pairVanish_iff.2 hc₂⟩
    ⟨mem_pairVanish_univ_iff.2
      (show singularCoboundary R (X × ℝ) R (n + 2) 0 = 0 from map_zero _),
      mem_pairVanish_univ_iff.2 (by
        change cochainCupAux (LinearMap.mul R R) (n + 2) 1 (n + 3)
            (singularCochainMap R R (n + 2) (lineProj (X × ℝ)) 0) (lineCocycle R (X × ℝ)).1 -
          singularCoboundary R ((X × ℝ) × ℝ) R (n + 2) c.1 = 0
        rw [hd, map_zero, map_zero, LinearMap.zero_apply, sub_zero])⟩
  have hy₁ : singularCoboundary R (X × ℝ) R (n + 1) y.1.1 = 0 := by
    have h : (0 : singularCochain (X × ℝ) R (n + 2)) -
        singularCoboundary R (X × ℝ) R (n + 1) y.1.1 = 0 := mem_pairVanish_univ_iff.1 hyd.1
    rwa [zero_sub, neg_eq_zero] at h
  have hy₂ : c.1 = cochainCupAux (LinearMap.mul R R) (n + 1) 1 (n + 2)
      (singularCochainMap R R (n + 1) (lineProj (X × ℝ)) y.1.1) (lineCocycle R (X × ℝ)).1 -
      singularCoboundary R ((X × ℝ) × ℝ) R (n + 1) y.2.1 :=
    sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hyd.2)
  obtain ⟨a, ha, e, he, h⟩ := exists_lineProduct_add
    ⟨y.1.1, mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.1)⟩ hy₁
  refine ⟨a, ha, ?_⟩
  set θ := cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
      (singularCochainMap R R n (lineProj (X × ℝ)) e) (lineCocycle R (X × ℝ)).1 - y.2.1 -
    (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n 1 (n + 1)
      (singularCochainMap R R n (planeProj X) a) ζ with hθdef
  have hθ : θ ∈ relativeCochains R _ R (offFirst X) (n + 1) ⊓
      relativeCochains R _ R (offZero (X × ℝ)) (n + 1) := by
    refine sub_mem (sub_mem ⟨?_, ?_⟩ ⟨?_, y.2.2⟩)
      (zsmul_mem (cochainCupAux_planeProj_mem a hζ) _)
    · exact mem_relativeCochains_iff_isVanishingOn.2
        (((mem_relativeCochains_iff_isVanishingOn.1 he).singularCochainMap R
          (lineProj (X × ℝ))).cochainCupAux_left (LinearMap.mul R R) 1 (n + 1) _)
    · exact mem_relativeCochains_iff_isVanishingOn.2
        ((mem_relativeCochains_iff_isVanishingOn.1
          (lineCocycle R (X × ℝ)).2.1).cochainCupAux_right (LinearMap.mul R R) n (n + 1) _)
    · exact mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.2)
  have hcd : c.1 - cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
      (singularCochainMap R R n (planeProj X) a) η.1 =
        singularCoboundary R ((X × ℝ) × ℝ) R (n + 1) θ := by
    have h' : y.1.1 = _ := h
    rw [hθdef, map_sub, map_sub, singularCoboundary_cochainCupAux_planeProj ha,
      singularCoboundary_cochainCupAux_of_cocycle _ (lineCocycle R (X × ℝ)).2.2,
      ← singularCochainMap_singularCoboundary, ← hη, map_sub, ← cochainCupAux_planeProduct,
      hy₂, h', map_add, map_add, LinearMap.add_apply]
    abel
  obtain ⟨e', he', h₂⟩ := mem_relativeCoboundaries_succ_iff.1
    (mem_relativeCoboundaries_union_of_coboundaryTo isOpen_preimage_offFirst
      isOpen_preimage_offZero_prod
      (sub_mem c.2 (mem_relativeCochains_iff_isVanishingOn.2
        ((mem_relativeCochains_iff_isVanishingOn.1 η.2.1).cochainCupAux_right
          (LinearMap.mul R R) n (n + 2) _))) hθ hcd.symm)
  exact ⟨e', he', (add_comm _ _).trans (eq_sub_iff_add_eq.1 h₂) |>.symm⟩

/-- **The Thom isomorphism of the trivial plane bundle.**  The cone of `φ ↦ q^* φ ⌣ η` is exact
over `X`. -/
theorem isExactAt_cone_plane (n : ℕ) :
    (CochainSystem.cone (thomHom (planeProj X) η)).IsExactAt univ n := by
  refine CochainSystem.isExactAt_cone _ univ ?_ ?_ ?_ ?_ n
  · intro b hb
    exact mem_pairVanish_univ_iff.2 (eq_zero_of_negSide
      (relativeCochains_le_of_subset (negSide_subset_offZero.trans subset_union_right) _ b.2)
      (mem_pairVanish_univ_iff.1 hb))
  · intro a b _ _
    exact trivial
  · intro m a b ha hb
    have h := mem_coboundaries_of_planeProduct_eq η hζ hη (mem_pairVanish_univ_iff.1 ha) b.2
      (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hb))
    cases m with
    | zero => exact ⟨0, mem_pairVanish_univ_iff.2 (by
        rw [map_zero, sub_zero]; exact mem_relativeCoboundaries_zero_iff.1 h)⟩
    | succ k =>
      obtain ⟨y, hy, e⟩ := mem_relativeCoboundaries_succ_iff.1 h
      exact ⟨⟨y, hy⟩, mem_pairVanish_univ_iff.2 (sub_eq_zero.2 e.symm)⟩
  · intro m c hc
    cases m with
    | zero =>
      have hc₁ : c.1 ∈ relativeCochains R _ R (offZero (X × ℝ)) 1 :=
        relativeCochains_le_of_subset subset_union_right _ c.2
      obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (cupHom (lineProj (X × ℝ))
          (lineCocycle R (X × ℝ)))).exists_primitive_vanish
        (isExactAt_cone_suspension R (X × ℝ) 1) (isExactAt_cone_suspension_offZero 0)
        (x := (0, ⟨c.1, hc₁⟩)) ⟨Submodule.zero_mem _, mem_pairVanish_iff.2
          (mem_relativeCochains_iff_isVanishingOn.1
            (relativeCochains_le_of_subset subset_union_left _ c.2))⟩
        ⟨mem_pairVanish_univ_iff.2 (show singularCoboundary R (X × ℝ) R 1 0 = 0 from map_zero _),
          mem_pairVanish_univ_iff.2 (by
          change cochainCupAux (LinearMap.mul R R) 1 1 2
              (singularCochainMap R R 1 (lineProj (X × ℝ)) 0) (lineCocycle R (X × ℝ)).1 -
            singularCoboundary R ((X × ℝ) × ℝ) R 1 c.1 = 0
          rw [show singularCoboundary R _ R 1 c.1 = 0 from mem_pairVanish_univ_iff.1 hc, map_zero,
            map_zero, LinearMap.zero_apply, sub_zero])⟩
      have hy0 : y.1.1 = 0 := eq_zero_of_negSide
        (mem_relativeCochains_iff_isVanishingOn.2
          ((mem_pairVanish_iff.1 hy.1).mono negSide_subset_offZero)) (by
        have h : (0 : singularCochain (X × ℝ) R 1) - singularCoboundary R (X × ℝ) R 0 y.1.1 = 0 :=
          mem_pairVanish_univ_iff.1 hyd.1
        rwa [zero_sub, neg_eq_zero] at h)
      have hy2 : c.1 = cochainCupAux (LinearMap.mul R R) 0 1 1
          (singularCochainMap R R 0 (lineProj (X × ℝ)) y.1.1) (lineCocycle R (X × ℝ)).1 -
          singularCoboundary R ((X × ℝ) × ℝ) R 0 y.2.1 :=
        sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hyd.2)
      have hvan : IsVanishingOn y.2.1 (offFirst X ∪ offZero (X × ℝ)) := by
        refine isVanishingOn_union_of_isVanishingOn_zero_of_isOpen_preimage (R := R)
          isOpen_preimage_offFirst isOpen_preimage_offZero_prod _ (mem_pairVanish_iff.1 hy.2)
          (mem_relativeCochains_iff_isVanishingOn.1 y.2.2) ?_
        have e : c.1 = -singularCoboundary R ((X × ℝ) × ℝ) R 0 y.2.1 := hy2.trans (by
          rw [hy0, map_zero, map_zero, LinearMap.zero_apply, zero_sub])
        rw [show singularCoboundary R ((X × ℝ) × ℝ) R 0 y.2.1 = -c.1 from
          (neg_eq_iff_eq_neg.1 e.symm)]
        exact mem_relativeCochains_iff_isVanishingOn.1 (neg_mem c.2)
      refine ⟨0, ⟨-y.2.1, neg_mem (mem_relativeCochains_iff_isVanishingOn.2 hvan)⟩,
        Submodule.zero_mem _, mem_pairVanish_univ_iff.2 ?_⟩
      change c.1 - 0 - singularCoboundary R _ R 0 (-y.2.1) = 0
      rw [hy2, hy0, map_zero, map_zero, LinearMap.zero_apply, map_neg]
      abel
    | succ k =>
      obtain ⟨a, ha, e, he, h⟩ := exists_planeProduct_add η hζ hη c (mem_pairVanish_univ_iff.1 hc)
      exact ⟨⟨a, mem_relativeCochains_empty a⟩, ⟨e, he⟩, mem_pairVanish_univ_iff.2 ha,
        mem_pairVanish_univ_iff.2 (show c.1 - _ - _ = 0 by
          rw [sub_sub]; exact sub_eq_zero.2 h)⟩

end OpenCochains
