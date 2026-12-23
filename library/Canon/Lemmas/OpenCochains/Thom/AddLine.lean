/-
The Thom isomorphism of the sum with a trivial complex line.
-/
import Canon.Lemmas.OpenCochains.Double
import Canon.Lemmas.OpenCochains.Thom.Degree

/-!
# Adding a trivial complex line

Let `S` be an open subset of a space `Y`.  The product with the class of the zero section of
`Y × ℂ` is an isomorphism from the cohomology of `(Y, S)` to that of `Y × ℂ` relative to the points
over `S` and those off the zero section.  Hence a Thom isomorphism of `f : Y → B` relative to `S`
gives one of `Y × ℂ → B`.

## Main results

* `OpenCochains.exists_line_add`, `OpenCochains.mem_relativeCoboundaries_of_line`: the relative
  Thom isomorphism of `Y × ℂ`.
* `OpenCochains.HasThomIso.addLine`: the composite.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set

namespace OpenCochains

variable {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]

/-- The cochains of `Y × ℂ` that vanish over `S` and off the zero section. -/
noncomputable abbrev lineCochains (R : Type) [CommRing R] (S : Set Y) (n : ℕ) :
    Submodule R (singularCochain (Y × ℂ) R n) :=
  relativeCochains R (Y × ℂ) R (sectionFst Y ⁻¹' S) n ⊓
    relativeCochains R (Y × ℂ) R (offSection Y) n

/-- The part of `Y × ℂ` over a subset is a product. -/
def overSubset (S : Set Y) : ↥S × ℂ ≃ₜ ↥(sectionFst Y ⁻¹' S) where
  toFun p := ⟨(p.1.1, p.2), p.1.2⟩
  invFun p := (⟨p.1.1, p.2⟩, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The inclusion of the part over a subset, as a product map. -/
theorem subsetInclusion_comp_overSubset (S : Set Y) :
    (subsetInclusion (sectionFst Y ⁻¹' S)).comp
        (overSubset S : C(↥S × ℂ, ↥(sectionFst Y ⁻¹' S))) =
      (subsetInclusion S).prodMap (ContinuousMap.id ℂ) :=
  rfl

variable {η₂ : relativeCocycles R (Y × ℂ) R (offSection Y) 2}
  (h₂ : (Submodule.Quotient.mk η₂ : relativeCohomology R (Y × ℂ) R (offSection Y) 2) =
    sectionClass R Y) {S : Set Y}

include h₂

/-- The cone of the Thom isomorphism of `Y × ℂ` is exact over every subset of `Y`. -/
theorem isExactAt_cone_subset (n : ℕ) :
    (CochainSystem.cone (thomHom (sectionFst Y) η₂)).IsExactAt S n := by
  refine isExactAt_thomHom_of_restrict _ ?_
  have hm : MapsTo ((subsetInclusion S).prodMap (ContinuousMap.id ℂ)) (offSection ↥S)
      (offSection Y) := fun _ hp => hp
  refine isExactAt_thomHom_of_homeomorph (h := overSubset S)
    (η' := relativeCocycleMap R R 2 _ hm η₂) ?_ ?_ ?_ (isExactAt_cone_section _ ?_ n)
  · exact fun _ => rfl
  · rfl
  · exact LinearMap.congr_fun
      ((congrArg (singularCochainMap R R 2) (subsetInclusion_comp_overSubset S).symm).trans
        (singularCochainMap_comp R R 2 _ _)) η₂.1
  · rw [← map_sectionClass (R := R) (subsetInclusion S), ← h₂]
    exact (relativeCohomology.map_mk R R 2 _ _ _).symm

/-- A cocycle of `Y × ℂ` vanishing over `S` and off the zero section is, up to a coboundary, the
product with a cocycle of `Y` vanishing on `S`. -/
theorem exists_line_add {n : ℕ} {c : singularCochain (Y × ℂ) R (n + 2)}
    (hc : c ∈ lineCochains R S (n + 2)) (hd : singularCoboundary R (Y × ℂ) R (n + 2) c = 0) :
    ∃ a ∈ relativeCochains R Y R S n, singularCoboundary R Y R n a = 0 ∧
      ∃ e ∈ lineCochains R S (n + 1),
        c = cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
            (singularCochainMap R R n (sectionFst Y) a) η₂.1 +
          singularCoboundary R (Y × ℂ) R (n + 1) e := by
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (thomHom (sectionFst Y) η₂)).exists_primitive_vanish
    (n := n + 1) (isExactAt_cone_section η₂ h₂ (n + 2)) (isExactAt_cone_subset h₂ (n + 1))
    (V := S) (x := (0, ⟨c, hc.2⟩)) ⟨Submodule.zero_mem _, mem_pairVanish_iff.2
      (mem_relativeCochains_iff_isVanishingOn.1 hc.1)⟩
    ⟨mem_pairVanish_univ_iff.2
      (show singularCoboundary R Y R (n + 1) 0 = 0 from map_zero _),
      mem_pairVanish_univ_iff.2 (by
        change cochainCupAux (LinearMap.mul R R) (n + 1) 2 (n + 3)
            (singularCochainMap R R (n + 1) (sectionFst Y) 0) η₂.1 -
          singularCoboundary R (Y × ℂ) R (n + 2) c = 0
        rw [hd, map_zero, map_zero, LinearMap.zero_apply, sub_zero])⟩
  refine ⟨y.1.1, mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.1), ?_,
    -y.2.1, neg_mem ⟨mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.2), y.2.2⟩,
    ?_⟩
  · have h : (0 : singularCochain Y R (n + 1)) - singularCoboundary R Y R n y.1.1 = 0 :=
      mem_pairVanish_univ_iff.1 hyd.1
    rwa [zero_sub, neg_eq_zero] at h
  · rw [map_neg, ← sub_eq_add_neg]
    exact sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hyd.2)

/-- A cocycle of `Y` vanishing on `S` whose product is a coboundary is a relative coboundary. -/
theorem mem_relativeCoboundaries_of_line {n : ℕ} {a : singularCochain Y R n}
    (ha : a ∈ relativeCochains R Y R S n) (had : singularCoboundary R Y R n a = 0)
    {e : singularCochain (Y × ℂ) R (n + 1)} (he : e ∈ lineCochains R S (n + 1))
    (h : singularCoboundary R (Y × ℂ) R (n + 1) e = cochainCupAux (LinearMap.mul R R) n 2 (n + 2)
      (singularCochainMap R R n (sectionFst Y) a) η₂.1) :
    a ∈ relativeCoboundaries R Y R S n := by
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (thomHom (sectionFst Y) η₂)).exists_primitive_vanish
    (n := n) (isExactAt_cone_section η₂ h₂ (n + 1)) (isExactAt_cone_subset h₂ n)
    (V := S) (x := (⟨a, mem_relativeCochains_empty a⟩, ⟨e, he.2⟩))
    ⟨mem_pairVanish_iff.2 (mem_relativeCochains_iff_isVanishingOn.1 ha), mem_pairVanish_iff.2
      (mem_relativeCochains_iff_isVanishingOn.1 he.1)⟩
    ⟨mem_pairVanish_univ_iff.2 had, mem_pairVanish_univ_iff.2 (sub_eq_zero.2 h.symm)⟩
  cases n with
  | zero =>
    rw [mem_relativeCoboundaries_zero_iff]
    exact (sub_zero a).symm.trans (mem_pairVanish_univ_iff.1 hyd.1)
  | succ i =>
    exact mem_relativeCoboundaries_succ_iff.2 ⟨y.1.1,
      mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.1),
      (sub_eq_zero.1 (mem_pairVanish_univ_iff.1 hyd.1)).symm⟩

omit h₂

/-- A cocycle of degree `1` vanishing over `S` and off the zero section is a coboundary. -/
theorem exists_line_primitive {c : singularCochain (Y × ℂ) R 1} (hc : c ∈ lineCochains R S 1)
    (hd : singularCoboundary R (Y × ℂ) R 1 c = 0) :
    ∃ e ∈ lineCochains R S 0, singularCoboundary R (Y × ℂ) R 0 e = c := by
  obtain ⟨η₂, h₂⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R Y)
  obtain ⟨y, hy, hyd⟩ := (CochainSystem.cone (thomHom (sectionFst Y) η₂)).exists_primitive_vanish
    (n := 0) (isExactAt_cone_section η₂ h₂ 1) (isExactAt_cone_subset h₂ 0)
    (V := S) (x := (0, ⟨c, hc.2⟩)) ⟨Submodule.zero_mem _, mem_pairVanish_iff.2
      (mem_relativeCochains_iff_isVanishingOn.1 hc.1)⟩
    ⟨mem_pairVanish_univ_iff.2 (show singularCoboundary R Y R 0 0 = 0 from map_zero _),
      mem_pairVanish_univ_iff.2 (by
        change cochainCupAux (LinearMap.mul R R) 0 2 2
            (singularCochainMap R R 0 (sectionFst Y) 0) η₂.1 -
          singularCoboundary R (Y × ℂ) R 1 c = 0
        rw [hd, map_zero, map_zero, LinearMap.zero_apply, sub_zero])⟩
  refine ⟨-y.2.1, neg_mem ⟨mem_relativeCochains_iff_isVanishingOn.2 (mem_pairVanish_iff.1 hy.2),
    y.2.2⟩, ?_⟩
  have h : c - (0 - singularCoboundary R (Y × ℂ) R 0 y.2.1) = 0 := mem_pairVanish_univ_iff.1 hyd.2
  rw [map_neg, ← zero_sub]
  exact (sub_eq_zero.1 h).symm

section Compose

variable {B : Type} [TopologicalSpace B] {f : C(Y, B)} {k : ℕ}

/-- A cochain vanishing on both parts that is the coboundary of such a cochain is a relative
coboundary of the union. -/
theorem exists_of_lineCochains (hS : IsOpen S) {n : ℕ} {c : singularCochain (Y × ℂ) R (n + 1)}
    (hc : c ∈ relativeCochains R (Y × ℂ) R (sectionFst Y ⁻¹' S ∪ offSection Y) (n + 1))
    {e : singularCochain (Y × ℂ) R n} (he : e ∈ lineCochains R S n)
    (h : singularCoboundary R (Y × ℂ) R n e = c) :
    ∃ e' : relativeCochains R (Y × ℂ) R (sectionFst Y ⁻¹' S ∪ offSection Y) n,
      c = singularCoboundary R (Y × ℂ) R n e'.1 := by
  obtain ⟨e', he', h'⟩ := mem_relativeCoboundaries_succ_iff.1
    (mem_relativeCoboundaries_union_of_coboundaryTo
      (isOpen_preimage_val_of_isOpen (hS.preimage (sectionFst Y).continuous) _)
      (isOpen_preimage_val_of_isOpen isOpen_offSection _) hc he h)
  exact ⟨⟨e', he'⟩, h'.symm⟩

/-- The product of a pulled back cochain with a cochain vanishing on both parts. -/
theorem cup_mem_lineCochains {n q N : ℕ} (a : singularCochain (Y × ℂ) R n)
    {z : singularCochain (Y × ℂ) R q} (hz : z ∈ lineCochains R S q) :
    cochainCupAux (LinearMap.mul R R) n q N a z ∈ lineCochains R S N :=
  ⟨mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 hz.1).cochainCupAux_right
        (LinearMap.mul R R) n N _),
    mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 hz.2).cochainCupAux_right
        (LinearMap.mul R R) n N _)⟩

variable (η₂) in
/-- The product of a cochain vanishing on `S` with the class of the zero section. -/
theorem cup_section_mem_lineCochains {n N : ℕ} {a : singularCochain Y R n}
    (ha : a ∈ relativeCochains R Y R S n) :
    cochainCupAux (LinearMap.mul R R) n 2 N (singularCochainMap R R n (sectionFst Y) a) η₂.1 ∈
      lineCochains R S N :=
  ⟨mem_relativeCochains_iff_isVanishingOn.2
      (((mem_relativeCochains_iff_isVanishingOn.1 ha).singularCochainMap R
        (sectionFst Y)).cochainCupAux_left (LinearMap.mul R R) 2 N _),
    mem_relativeCochains_iff_isVanishingOn.2
      ((mem_relativeCochains_iff_isVanishingOn.1 η₂.2.1).cochainCupAux_right
        (LinearMap.mul R R) n N _)⟩

variable {η₁ : relativeCocycles R Y R S (k + 1)}

/-- The iterated product is the product with the product. -/
theorem cochainCupAux_addLine (f : C(Y, B)) (n : ℕ) (a : singularCochain B R n) :
    cochainCupAux (LinearMap.mul R R) (n + (k + 1)) 2 (n + (k + 1) + 2)
        (singularCochainMap R R (n + (k + 1)) (sectionFst Y)
          (cochainCupAux (LinearMap.mul R R) n (k + 1) (n + (k + 1))
            (singularCochainMap R R n f a) η₁.1)) η₂.1 =
      cochainCupAux (LinearMap.mul R R) n (k + 3) (n + (k + 3))
        (singularCochainMap R R n (f.comp (sectionFst Y)) a)
        (cochainCupAux (LinearMap.mul R R) (k + 1) 2 (k + 3)
          (singularCochainMap R R (k + 1) (sectionFst Y) η₁.1) η₂.1) := by
  rw [singularCochainMap_cochainCupAux, singularCochainMap_comp, LinearMap.comp_apply]
  exact funext fun s => cochainCup_assoc (LinearMap.mul R R) (LinearMap.mul R R)
    (LinearMap.mul R R) (LinearMap.mul R R) mul_assoc n (k + 1) 2 _ _ _ s

/-- **Thom isomorphisms compose.**  If the product with `η₁` is an isomorphism for `f`, then the
product with a cocycle of the class of `η₁ ⌣ η₂` is one for `Y × ℂ → Y → B`. -/
theorem HasThomIso.addLine (h₁ : HasThomIso f η₁) (hS : IsOpen S)
    (h₂ : (Submodule.Quotient.mk η₂ : relativeCohomology R (Y × ℂ) R (offSection Y) 2) =
      sectionClass R Y)
    {η : relativeCocycles R (Y × ℂ) R (sectionFst Y ⁻¹' S ∪ offSection Y) (k + 2 + 1)}
    {ζ : singularCochain (Y × ℂ) R (k + 2)} (hζ : ζ ∈ lineCochains R S (k + 2))
    (hη : η.1 - cochainCupAux (LinearMap.mul R R) (k + 1) 2 (k + 3)
        (singularCochainMap R R (k + 1) (sectionFst Y) η₁.1) η₂.1 =
      singularCoboundary R (Y × ℂ) R (k + 2) ζ) :
    HasThomIso (f.comp (sectionFst Y)) η where
  zero c hc := by
    obtain ⟨θ, hθ⟩ := Submodule.Quotient.mk_surjective _ (sectionClass R Y)
    exact mem_pairVanish_univ_iff.1
      (CochainSystem.isExactAt_zero_of_isExactAt_cone (thomHom (sectionFst Y) θ)
        (isExactAt_cone_section θ hθ 0) (U := univ)
        ⟨c.1, relativeCochains_le_of_subset subset_union_right _ c.2⟩
        (mem_pairVanish_univ_iff.2 hc))
  primitive n hn c hc := by
    have hcl : c.1 ∈ lineCochains R S (n + 1) :=
      ⟨relativeCochains_le_of_subset subset_union_left _ c.2,
        relativeCochains_le_of_subset subset_union_right _ c.2⟩
    suffices h : ∃ e ∈ lineCochains R S n, singularCoboundary R (Y × ℂ) R n e = c.1 by
      obtain ⟨e, he, h⟩ := h
      exact exists_of_lineCochains hS c.2 he h
    cases n with
    | zero => exact exists_line_primitive hcl hc
    | succ m =>
      obtain ⟨a, ha, had, e, he, hce⟩ := exists_line_add h₂ hcl hc
      cases m with
      | zero =>
        have h0 : a = 0 := h₁.zero ⟨a, ha⟩ had
        refine ⟨e, he, ?_⟩
        rw [hce, h0, map_zero, map_zero, LinearMap.zero_apply]
        exact (zero_add _).symm
      | succ i =>
        obtain ⟨b, hb⟩ := h₁.primitive i (by omega) ⟨a, ha⟩ had
        refine ⟨cochainCupAux (LinearMap.mul R R) i 2 (i + 2)
          (singularCochainMap R R i (sectionFst Y) b.1) η₂.1 + e,
          add_mem (cup_section_mem_lineCochains η₂ b.2) he, ?_⟩
        rw [map_add, singularCoboundary_cochainCupAux_of_cocycle _ η₂.2.2,
          ← singularCochainMap_singularCoboundary, ← hb, hce]
  cup_add n c hc := by
    obtain ⟨a, ha, had, e, he, hce⟩ := exists_line_add (n := n + (k + 1)) h₂
      ⟨relativeCochains_le_of_subset subset_union_left _ c.2,
        relativeCochains_le_of_subset subset_union_right _ c.2⟩ hc
    obtain ⟨b, e', hb⟩ := h₁.cup_add n ⟨a, ha⟩ had
    have hb' : singularCoboundary R (Y × ℂ) R n
        (singularCochainMap R R n (f.comp (sectionFst Y)) b.1) = 0 := by
      rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 b.2, map_zero]
    obtain ⟨e'', h⟩ := exists_of_lineCochains hS (n := n + (k + 2))
      (c := c.1 - cochainCupAux (LinearMap.mul R R) n (k + 3) (n + (k + 3))
        (singularCochainMap R R n (f.comp (sectionFst Y)) b.1) η.1)
      (e := cochainCupAux (LinearMap.mul R R) (n + k) 2 (n + (k + 2))
          (singularCochainMap R R (n + k) (sectionFst Y) e'.1) η₂.1 + e -
        (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n (k + 2) (n + (k + 2))
          (singularCochainMap R R n (f.comp (sectionFst Y)) b.1) ζ)
      (sub_mem c.2 (mem_relativeCochains_iff_isVanishingOn.2
        ((mem_relativeCochains_iff_isVanishingOn.1 η.2.1).cochainCupAux_right
          (LinearMap.mul R R) n (n + (k + 3)) _)))
      (sub_mem (add_mem (cup_section_mem_lineCochains η₂ e'.2) he)
        (zsmul_mem (cup_mem_lineCochains _ hζ) _)) (by
        have h₃ : cochainCupAux (LinearMap.mul R R) (n + (k + 1)) 2 (n + (k + 1) + 2)
            (singularCochainMap R R (n + (k + 1)) (sectionFst Y) a) η₂.1 =
          cochainCupAux (LinearMap.mul R R) n (k + 3) (n + (k + 3))
              (singularCochainMap R R n (f.comp (sectionFst Y)) b.1)
              (cochainCupAux (LinearMap.mul R R) (k + 1) 2 (k + 3)
                (singularCochainMap R R (k + 1) (sectionFst Y) η₁.1) η₂.1) +
            cochainCupAux (LinearMap.mul R R) (n + k + 1) 2 (n + k + 3)
              (singularCochainMap R R (n + k + 1) (sectionFst Y)
                (singularCoboundary R Y R (n + k) e'.1)) η₂.1 := by
          refine (congrArg (fun x => cochainCupAux (LinearMap.mul R R) (n + (k + 1)) 2
            (n + (k + 1) + 2) (singularCochainMap R R (n + (k + 1)) (sectionFst Y) x) η₂.1)
              hb).trans ?_
          rw [map_add, map_add, LinearMap.add_apply, cochainCupAux_addLine]
          rfl
        have h₄ := singularCoboundary_cup_of_cocycle hb' ζ
        have h₅ : singularCoboundary R (Y × ℂ) R (n + (k + 2))
            (cochainCupAux (LinearMap.mul R R) (n + k) 2 (n + (k + 2))
              (singularCochainMap R R (n + k) (sectionFst Y) e'.1) η₂.1) =
            cochainCupAux (LinearMap.mul R R) (n + k + 1) 2 (n + k + 3)
              (singularCochainMap R R (n + k + 1) (sectionFst Y)
                (singularCoboundary R Y R (n + k) e'.1)) η₂.1 := by
          rw [singularCochainMap_singularCoboundary]
          exact singularCoboundary_cochainCupAux_of_cocycle _ η₂.2.2
        have aux : ∀ A B C D : singularCochain (Y × ℂ) R (n + (k + 3)),
            A + B - (C - D) = D + A + B - C := fun A B C D => by abel
        rw [map_sub, map_add, h₄, h₅, ← hη, map_sub, hce, h₃]
        exact aux _ _ _ _)
    exact ⟨b, e'', (sub_eq_iff_eq_add'.1 h)⟩
  injective n φ b hb := by
    have hφ : singularCoboundary R (Y × ℂ) R n
        (singularCochainMap R R n (f.comp (sectionFst Y)) φ.1) = 0 := by
      rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 φ.2, map_zero]
    obtain ⟨b', hb', h⟩ := mem_relativeCoboundaries_succ_iff.1
      (mem_relativeCoboundaries_of_line (n := n + k + 1) h₂ (S := S)
        (a := cochainCupAux (LinearMap.mul R R) n (k + 1) (n + (k + 1))
          (singularCochainMap R R n f φ.1) η₁.1)
        (mem_relativeCochains_iff_isVanishingOn.2
          ((mem_relativeCochains_iff_isVanishingOn.1 η₁.2.1).cochainCupAux_right
            (LinearMap.mul R R) n (n + (k + 1)) _)) (by
          refine (singularCoboundary_cochainCupAux_of_cocycle _ η₁.2.2).trans ?_
          rw [← singularCochainMap_singularCoboundary, LinearMap.mem_ker.1 φ.2, map_zero, map_zero,
            LinearMap.zero_apply])
        (e := b.1 - (-1 : ℤ) ^ n • cochainCupAux (LinearMap.mul R R) n (k + 2) (n + (k + 2))
          (singularCochainMap R R n (f.comp (sectionFst Y)) φ.1) ζ)
        (sub_mem ⟨relativeCochains_le_of_subset subset_union_left _ b.2,
          relativeCochains_le_of_subset subset_union_right _ b.2⟩
          (zsmul_mem (cup_mem_lineCochains _ hζ) _)) (by
          have h₄ := singularCoboundary_cup_of_cocycle hφ ζ
          refine ((map_sub (singularCoboundary R (Y × ℂ) R (n + (k + 2))) _ _).trans
            (congrArg₂ (· - ·) hb h₄)).trans ?_
          rw [← hη, map_sub]
          exact (sub_sub_cancel _ _).trans (cochainCupAux_addLine f n φ.1).symm))
    exact h₁.injective n φ ⟨b', hb'⟩ h

/-- A part over an open subset is open in the union with the points off the zero section. -/
theorem isOpen_preimage_over (hS : IsOpen S) :
    IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' S) :
      Set ↥(Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ) : Set (Y × ℂ))) :=
  isOpen_preimage_fst_of_isOpen hS _

/-- The points off the zero section are open in the union with a part over a subset. -/
theorem isOpen_preimage_off (S : Set Y) :
    IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) :
      Set ↥(Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ) : Set (Y × ℂ))) :=
  isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton

/-- **Thom isomorphisms compose, for classes.**  If the product with the cocycles of the class `u`
is an isomorphism for `f`, then the product with the cocycles of the cross product of `u` with the
class of the origin of `ℂ` is one for `Y × ℂ → Y → B`. -/
theorem hasThomIso_crossProduct (hS : IsOpen S) {u : relativeCohomology R Y R S (k + 1)}
    (hu : ∀ η₁ : relativeCocycles R Y R S (k + 1),
      (Submodule.Quotient.mk η₁ : relativeCohomology R Y R S (k + 1)) = u → HasThomIso f η₁)
    (η : relativeCocycles R (Y × ℂ) R (Prod.fst ⁻¹' S ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℂ)) (k + 2 + 1))
    (hη : (Submodule.Quotient.mk η : relativeCohomology R (Y × ℂ) R _ (k + 1 + 2)) =
      relativeCohomology.crossProduct R (isOpen_preimage_over hS) (isOpen_preimage_off S) u
        (complexClass R)) :
    HasThomIso (f.comp (sectionFst Y)) η := by
  obtain ⟨η₁, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (complexClass R)
  let η₂ : relativeCocycles R (Y × ℂ) R (offSection Y) 2 := relativeCocycleMap R R 2
    (⟨Prod.snd, continuous_snd⟩ : C(Y × ℂ, ℂ)) mapsTo_snd_offSection φ
  have h₂ : (Submodule.Quotient.mk η₂ : relativeCohomology R (Y × ℂ) R (offSection Y) 2) =
      sectionClass R Y := by
    rw [← map_snd_complexClass (X := Y), ← hφ]
    rfl
  obtain ⟨χ, hχ, ⟨θ, hθ, hd⟩, he⟩ := exists_triadCupProduct_mk (LinearMap.mul R R)
    (isOpen_preimage_over hS) (isOpen_preimage_off S)
    (relativeCocycleMap R R (k + 1) (sectionFst Y) (mapsTo_preimage Prod.fst S) η₁) η₂
  refine HasThomIso.congr (η := ⟨χ, hχ⟩) ((hu η₁ rfl).addLine hS h₂ hθ hd.symm) ?_
  rw [hη, relativeCohomology.crossProduct_apply, ← hφ]
  exact he.symm

end Compose

end OpenCochains
