import Canon.Lemmas.MainEquivalence.RootRatio.TwistedLattice

/-!
# Classes of a twisted bundle modulo a lattice

The cohomology of the two-chart complex of a twisted bundle modulo that of a lattice are the
sections of the bundle on the disc modulo the lattice, read in the generator of the twist on the
disc.

## Main definitions

* `MainEquivalence.RootRatio.IsTwistedClass`: a section on the disc as the class of a pair.
* `MainEquivalence.RootRatio.twistedClasses`: the classes.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor LanglandsSpectral
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S : Over (Spec (CommRingCat.of k))} [IsAffine S.left] {c : DiscSquare H (C ⊗ S)}
  {U₀ U₁ : C.left.affineOpens} {F F' : c.Side} {V : FDComod.{u, u} k H} {M M' : ℕ}
  {W : S.left.affineOpens} {g : Γ(C.left, U₀.1 ⊓ U₁.1)}

/-- Values commute with the functions on the base. -/
theorem discValue_smul {U : C.left.Opens} (e : Γ(c.D.left, discOver c U)) (r : Γ(S.left, W.1))
    (s : Γ(bundle F V, box C.hom S U W.1)) :
    discValue F V e W.1 (r • s) =
      resDisc c (c.j.left.preimage_mono (box_le_preimage U W.1)) (discBaseHom c W r) •
        discValue F V e W.1 s := by
  have key : resDisc c (c.j.left.preimage_mono (box_le_preimage U W.1)) (discBaseHom c W r) =
      c.j.left.appLE (box C.hom S U W.1) (c.j.left ⁻¹ᵁ box C.hom S U W.1) le_rfl
        ((pullback.snd C.hom S.hom).appLE W.1 (box C.hom S U W.1) (box_le_preimage U W.1) r) := by
    have e := ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE c.j.left
      (pullback.snd C.hom S.hom) W.1 (box C.hom S U W.1) (c.j.left ⁻¹ᵁ box C.hom S U W.1)
      (box_le_preimage U W.1) le_rfl) r
    rw [CommRingCat.comp_apply] at e
    refine Eq.trans ?_ e.symm
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
  rw [key, discValue_apply, discValue_apply, smul_comm]
  exact congrArg (_ • ·) (comparisonHom_smul F.m V _ _ s)

variable (F M) in
/-- A section on the disc over an open of the base is the class of a pair: on each chart it agrees
with the value of the pair modulo the lattice. -/
def IsTwistedClass (T : DiscTwist c g) (p : Γ(bundle F' V, box C.hom S U₀.1 W.1) ×
      Γ(bundle F' V, box C.hom S U₁.1 W.1))
    (n : Γ(F'.Q.associatedBundle V, (discBase c W).1)) : Prop :=
  (F'.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) n -
      discValue F' V T.unit₀ W.1 p.1 ∈ F.image F' V M (discOpen c.isDiscAlong (boxOpen U₀ W)) ∧
  (F'.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) n -
      discValue F' V T.unit₁ W.1 p.2 ∈ F.image F' V M (discOpen c.isDiscAlong (boxOpen U₁ W))

variable {T : DiscTwist c g} {p q : Γ(bundle F' V, box C.hom S U₀.1 W.1) ×
    Γ(bundle F' V, box C.hom S U₁.1 W.1)} {n l : Γ(F'.Q.associatedBundle V, (discBase c W).1)}
  (hcov : U₀.1 ⊔ U₁.1 = ⊤)

include hcov in
/-- A section is a class of zero when it is in the lattice. -/
theorem IsTwistedClass.mem_image (h : IsTwistedClass F M T p n) (h' : IsTwistedClass F M T p l) :
    n - l ∈ F.image F' V M (discBase c W) := by
  refine class_unique c.isDiscAlong c.opensRange_κ (discBase c W).2
    (W₀ := boxOpen U₀ W) (W₁ := boxOpen U₁ W) (box_le_preimage U₀.1 W.1)
    (box_le_preimage U₁.1 W.1) (preimage_le_box_sup hcov) ?_ ?_
  · rw [res_sub]
    simpa using sub_mem h.1 h'.1
  · rw [res_sub]
    simpa using sub_mem h.2 h'.2

include hcov in
/-- Two classes of one pair differ by the lattice. -/
theorem IsTwistedClass.classMk_eq (h : IsTwistedClass F M T p n)
    (h' : IsTwistedClass F M T p l) :
    classMk c F F' V M W n = classMk c F F' V M W l := by
  rw [← sub_eq_zero, ← map_sub, classMk_eq_zero]
  exact h.mem_image hcov h'

/-- Classes add. -/
theorem IsTwistedClass.add (h : IsTwistedClass F M T p n) (h' : IsTwistedClass F M T q l) :
    IsTwistedClass F M T (p + q) (n + l) := by
  refine ⟨?_, ?_⟩
  · rw [res_add, Prod.fst_add, map_add, add_sub_add_comm]
    exact add_mem h.1 h'.1
  · rw [res_add, Prod.snd_add, map_add, add_sub_add_comm]
    exact add_mem h.2 h'.2

/-- Classes commute with the functions on the base. -/
theorem IsTwistedClass.smul (r : Γ(S.left, W.1)) (h : IsTwistedClass F M T p n) :
    IsTwistedClass F M T (r • p) (discBaseHom c W r • n) := by
  refine ⟨?_, ?_⟩
  · rw [Prod.smul_fst, discValue_smul, Scheme.Modules.res_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ h.1
  · rw [Prod.smul_snd, discValue_smul, Scheme.Modules.res_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ h.2

variable [IsSeparated C.hom] [(C ⊗ S).left.IsSeparated] (T) (hL : F.IsLattice F' V M M')

/-- A pair with differential in the lattice has a class. -/
theorem exists_isTwistedClass
    (p : Submodule.comap (twistedDiff (bundle F' V) W.1 U₀.1 U₁.1 g)
      (LinearMap.range (twistedInclusion (W := W) hL T hcov).i₁)) :
    ∃ n, IsTwistedClass F M T p.1 n := by
  have h := (discValue_mem_image_iff hL (U := infOpen U₀ U₁) T.isUnitInf
    (twistedDiff (bundle F' V) W.1 U₀.1 U₁.1 g p.1)).2 p.2
  rw [discValue_twistedDiff] at h
  exact exists_class c.isDiscAlong c.opensRange_κ hL.partner (discBase c W).2
    (W₀ := boxOpen U₀ W) (W₁ := boxOpen U₁ W) (W₀₁ := boxOpen (infOpen U₀ U₁) W)
    (box_le_preimage U₀.1 W.1) (box_le_preimage U₁.1 W.1) (preimage_le_box_sup hcov)
    (box_mono inf_le_left le_rfl) (box_mono inf_le_right le_rfl)
    (fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩) _ _ h

/-- The class of a pair with differential in the lattice. -/
def twistedClass :
    Submodule.comap (twistedDiff (bundle F' V) W.1 U₀.1 U₁.1 g)
        (LinearMap.range (twistedInclusion (W := W) hL T hcov).i₁) →ₗ[Γ(S.left, W.1)]
      ClassModule c F F' V M W where
  toFun p := classMk c F F' V M W (exists_isTwistedClass T hcov hL p).choose
  map_add' p q := by
    rw [← map_add]
    exact (exists_isTwistedClass T hcov hL (p + q)).choose_spec.classMk_eq hcov
      ((exists_isTwistedClass T hcov hL p).choose_spec.add
        (exists_isTwistedClass T hcov hL q).choose_spec)
  map_smul' r p := (exists_isTwistedClass T hcov hL (r • p)).choose_spec.classMk_eq hcov
    ((exists_isTwistedClass T hcov hL p).choose_spec.smul r)

/-- The class is that of any section agreeing with the values of the pair modulo the lattice. -/
theorem twistedClass_eq
    (p : Submodule.comap (twistedDiff (bundle F' V) W.1 U₀.1 U₁.1 g)
      (LinearMap.range (twistedInclusion (W := W) hL T hcov).i₁))
    {n : Γ(F'.Q.associatedBundle V, (discBase c W).1)} (h : IsTwistedClass F M T p.1 n) :
    twistedClass T hcov hL p = classMk c F F' V M W n :=
  (exists_isTwistedClass T hcov hL p).choose_spec.classMk_eq hcov h

/-- **The classes of a lattice in the complex of a twisted bundle.** -/
def twistedClasses : (twistedInclusion (W := W) hL T hcov).Classes (ClassModule c F F' V M W) where
  cls := twistedClass T hcov hL
  surjective t := by
    obtain ⟨n, rfl⟩ := classMk_surjective t
    obtain ⟨s₀, h₀⟩ := exists_discValue_sub_mem hL T.isUnit₀
      ((F'.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) n)
    obtain ⟨s₁, h₁⟩ := exists_discValue_sub_mem hL T.isUnit₁
      ((F'.Q.associatedBundle V).res (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) n)
    have h := sub_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W))
      (c.j.left.preimage_mono (box_mono inf_le_right le_rfl)) h₁)
      (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen (infOpen U₀ U₁) W))
      (c.j.left.preimage_mono (box_mono inf_le_left le_rfl)) h₀)
    rw [res_sub, res_sub, Scheme.Modules.res_res, Scheme.Modules.res_res, sub_sub_sub_cancel_right,
      ← discValue_twistedDiff T (s₀, s₁)] at h
    exact ⟨⟨(s₀, s₁), (discValue_mem_image_iff hL (U := infOpen U₀ U₁) T.isUnitInf _).1 h⟩,
      twistedClass_eq T hcov hL _ ⟨by simpa using neg_mem h₀, by simpa using neg_mem h₁⟩⟩
  ker p := by
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_isTwistedClass T hcov hL p
      rw [twistedClass_eq T hcov hL p hn, classMk_eq_zero] at h
      have h₀ : discValue F' V T.unit₀ W.1 p.1.1 ∈
          F.image F' V M (discOpen c.isDiscAlong (boxOpen U₀ W)) := by
        simpa using sub_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₀ W))
          (c.j.left.preimage_mono (box_le_preimage U₀.1 W.1)) h) hn.1
      have h₁ : discValue F' V T.unit₁ W.1 p.1.2 ∈
          F.image F' V M (discOpen c.isDiscAlong (boxOpen U₁ W)) := by
        simpa using sub_mem (res_mem_discImage (B := discOpen c.isDiscAlong (boxOpen U₁ W))
          (c.j.left.preimage_mono (box_le_preimage U₁.1 W.1)) h) hn.2
      obtain ⟨m₀, hm₀⟩ := (discValue_mem_image_iff hL T.isUnit₀ _).1 h₀
      obtain ⟨m₁, hm₁⟩ := (discValue_mem_image_iff hL T.isUnit₁ _).1 h₁
      exact ⟨(m₀, m₁), Prod.ext hm₀ hm₁⟩
    · rintro ⟨⟨m₀, m₁⟩, hm⟩
      have hn : IsTwistedClass F M T p.1
        (0 : Γ(F'.Q.associatedBundle V, (discBase c W).1)) := by
        have hres : ∀ {A : c.D.left.Opens} (hA : A ≤ (discBase c W).1),
            (F'.Q.associatedBundle V).res hA 0 = 0 := fun _ => map_zero _
        rw [← hm]
        refine ⟨?_, ?_⟩
        · rw [hres, zero_sub, neg_mem_iff]
          exact (discValue_mem_image_iff hL T.isUnit₀ _).2 ⟨m₀, rfl⟩
        · rw [hres, zero_sub, neg_mem_iff]
          exact (discValue_mem_image_iff hL T.isUnit₁ _).2 ⟨m₁, rfl⟩
      rw [twistedClass_eq T hcov hL p hn, map_zero]

end MainEquivalence.RootRatio

end
