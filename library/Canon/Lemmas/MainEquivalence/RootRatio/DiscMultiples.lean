import Canon.Lemmas.LanglandsTheory.DetRatio.ClassLocal
import Canon.Lemmas.LanglandsTheory.DetRatio.RunDiscSquare
import Canon.Lemmas.MainEquivalence.RootRatio.FrameScalar

/-!
# Frames and lattices on a disc over the whole base

Sections on the whole disc are a frame when every section has unique coordinates in them modulo the
lattice.  Lattices of two sides are given by the multiples of their sections by powers of the ideal.

## Main definitions

* `MainEquivalence.RootRatio.discParam`: the algebra as functions on the disc.
* `MainEquivalence.RootRatio.multiples`: the multiples by a power of the ideal.

## Main results

* `MainEquivalence.RootRatio.frameClass_smul`: classes are linear over the algebra.
* `MainEquivalence.RootRatio.isFrame_of_existsUnique`: frames by unique coordinates.
* `MainEquivalence.RootRatio.isLattice_of_multiples`: lattices in terms of multiples.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)}
  {E F : c.Side} {V : FDComod.{u, u} k H} {M M₁ p : ℕ}

/-- Sections on the disc that are a basis modulo the lattice over an open of the base are so over
every smaller one. -/
theorem IsClassBasis.exists_res (hF : E.IsLattice F V M M₁) {v : Fin p → SideSections F V}
    {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1)
    {β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)}
    (hβ : IsClassBasis E M v β) :
    ∃ γ : Basis (Fin p) Γ((testScheme R).left, W'.1) (ClassModule c E F V M W'),
      IsClassBasis E M v γ := by
  let u : ClassModule c E F V M W →+ ClassModule c E F V M W' :=
    QuotientAddGroup.lift (E.image F V M (discBase c W)).toAddSubgroup
      ((classMk c E F V M W').comp ((F.Q.associatedBundle V).presheaf.map
        (homOfLE (discBase_mono (c := c) h)).op).hom) fun x hx => by
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, classMk_eq_zero]
        exact res_mem_discImage (A := discBase c W) (B := discBase c W')
          (discBase_mono (c := c) h) hx
  obtain ⟨γ, hγ⟩ := exists_basis_image u (isBaseChangeMap_of_classMk h hF u fun _ => rfl) β
  exact ⟨γ, fun i => (hγ i).trans ((congrArg u (hβ i)).trans
    (congrArg (classMk c E F V M W') (Scheme.Modules.res_res _ _ _)))⟩

variable (R) in
/-- Elements of the algebra are the functions on the whole base. -/
theorem bijective_openParam_top :
    Function.Bijective (openParam R ⟨⊤, isAffineOpen_top (testScheme R).left⟩) := by
  have e : ∀ a, openParam R ⟨⊤, isAffineOpen_top (testScheme R).left⟩ a =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv a := fun a =>
    ConcreteCategory.congr_hom ((testScheme R).left.presheaf.map_id _) _
  have h := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  exact ⟨fun a b hab => h.1 ((e a).symm.trans (hab.trans (e b))), fun x =>
    (h.2 x).imp fun a ha => (e a).trans ha⟩

variable (c) in
/-- The algebra as functions on the whole disc. -/
def discParam : R →+* Γ(c.D.left, (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1) :=
  (discBaseHom c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).comp
    (openParam R ⟨⊤, isAffineOpen_top (testScheme R).left⟩)

/-- Functions on the base restrict to functions on the disc. -/
theorem map_discBaseHom {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1)
    (r : Γ((testScheme R).left, W.1)) :
    c.D.left.presheaf.map (homOfLE (discBase_mono (c := c) h)).op (discBaseHom c W r) =
      discBaseHom c W' ((testScheme R).left.presheaf.map (homOfLE h).op r) := by
  simp only [discBaseHom, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

/-- Classes are linear. -/
theorem frameClass_smul (W : (testScheme R).left.affineOpens) (a : R) (s : SideSections F V) :
    frameClass E M W (discParam c a • s) = openParam R W a • frameClass E M W s := by
  rw [frameClass, Scheme.Modules.res_smul, frameClass, smul_classMk]
  refine congrArg (fun r => classMk c E F V M W (r • _)) ?_
  refine (map_discBaseHom (W := ⟨⊤, isAffineOpen_top (testScheme R).left⟩) (W' := W) le_top
    (openParam R ⟨⊤, isAffineOpen_top (testScheme R).left⟩ a)).trans (congrArg (discBaseHom c W) ?_)
  exact res_openParam (W := ⟨⊤, isAffineOpen_top (testScheme R).left⟩) le_top a

/-- Over the whole base only the lattice has class zero. -/
theorem frameClass_top_eq_zero {s : SideSections F V} :
    frameClass E M ⟨⊤, isAffineOpen_top (testScheme R).left⟩ s = 0 ↔
      s ∈ E.image F V M (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩) := by
  refine classMk_eq_zero.trans (Iff.of_eq (congrArg (· ∈ _) ?_))
  exact Scheme.Modules.res_self s

/-- **Sections on the disc are a frame** when every section has unique coordinates modulo the
lattice. -/
theorem isFrame_of_existsUnique (hF : E.IsLattice F V M M₁) {v : Fin p → SideSections F V}
    (hv : ∀ x : SideSections F V, ∃! a : Fin p → R, x - ∑ i, discParam c (a i) • v i ∈
      E.image F V M (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩)) :
    IsFrame E M v := by
  suffices h : ∀ W : (testScheme R).left.affineOpens, Function.Bijective (openParam R W) →
      (∀ x : SideSections F V, frameClass E M W x = 0 ↔
        x ∈ E.image F V M (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩)) →
      Function.Surjective (frameClass (F := F) (V := V) E M W) →
        ∃ β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W),
          IsClassBasis E M v β by
    obtain ⟨β, hβ⟩ := h _ (bijective_openParam_top R) (fun x => frameClass_top_eq_zero) fun x =>
      (classMk_surjective x).imp fun s hs =>
        (congrArg (classMk c E F V M _) (Scheme.Modules.res_self s)).trans hs
    exact fun W => hβ.exists_res hF le_top
  intro W hR h0 hsurj
  have hs (x : SideSections F V) (a : Fin p → R) :
      frameClass E M W (x - ∑ i, discParam c (a i) • v i) =
      frameClass E M W x - ∑ i, openParam R W (a i) • frameClass E M W (v i) := by
    let φ : SideSections F V →+ ClassModule c E F V M W :=
      (classMk c E F V M W).comp ((F.Q.associatedBundle V).presheaf.map
        (homOfLE (discBase_mono (c := c) le_top)).op).hom
    refine (map_sub φ _ _).trans (congrArg (φ x - ·) ((map_sum φ _ _).trans ?_))
    exact Finset.sum_congr rfl fun i _ => frameClass_smul W (a i) (v i)
  have hli : LinearIndependent Γ((testScheme R).left, W.1) fun i => frameClass E M W (v i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    choose a ha using fun i => hR.2 (g i)
    have h := (hv 0).unique (y₁ := a) (y₂ := 0) ?_ ?_
    · exact fun i => by rw [← ha, h, Pi.zero_apply, map_zero]
    · have e : frameClass E M W (0 : SideSections F V) = 0 := (h0 0).2 (Submodule.zero_mem _)
      rw [← h0, hs, e]
      simp only [ha, hg, sub_zero]
    · have e : ∑ i, discParam c ((0 : Fin p → R) i) • v i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply, map_zero, zero_smul]
      rw [e, sub_zero]
      exact Submodule.zero_mem _
  have hsp : ⊤ ≤ Submodule.span Γ((testScheme R).left, W.1)
      (Set.range fun i => frameClass E M W (v i)) := by
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨a, ha, -⟩ := hv x
    have h := (h0 _).2 ha
    rw [hs, sub_eq_zero] at h
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨.mk hli hsp, fun i => Basis.mk_apply hli hsp i⟩

variable (F V) in
/-- The multiples by a power of the ideal of the sections on the disc of a side. -/
def multiples (e : ℕ) : Submodule Γ(c.D.left, (⊤ : c.D.left.Opens))
    Γ(F.Q.associatedBundle V, (⊤ : c.D.left.Opens)) :=
  ((c.I ^ e).comap c.j.left).ideal ⟨⊤, isAffineOpen_top c.D.left⟩ • ⊤

/-- Multiples, in other letters for functions and sections. -/
theorem mem_multiples_iff {S N : Type u} [CommRing S] [AddCommGroup N] [Module S N]
    (φ : S →+* Γ(c.D.left, (⊤ : c.D.left.Opens))) (hφ : Function.Surjective φ)
    {g : N → Γ(F.Q.associatedBundle V, (⊤ : c.D.left.Opens))} (hg : Function.Bijective g)
    (hadd : ∀ x y, g (x + y) = g x + g y) (hsmul : ∀ a x, g (a • x) = φ a • g x) {J : Ideal S}
    {e : ℕ} (hJ : ((c.I ^ e).comap c.j.left).ideal ⟨⊤, isAffineOpen_top c.D.left⟩ = J.map φ)
    (x : N) : g x ∈ multiples F V e ↔ x ∈ J • (⊤ : Submodule S N) := by
  rw [multiples, hJ]
  exact mem_map_smul_top_iff φ hφ g hg hadd hsmul J x

/-- The lattice of two sides in terms of multiples. -/
theorem mem_image_iff {e : ℕ} {t : Γ(F.Q.associatedBundle V, (⊤ : c.D.left.Opens))} :
    t ∈ E.image F V e ⟨⊤, isAffineOpen_top c.D.left⟩ ↔
      ∃ s ∈ multiples E V e, (s, t) ∈ partners E.d F.d V (⊤ : c.D.left.Opens) :=
  mem_discImage

/-- Lattices in terms of multiples. -/
theorem isLattice_of_multiples {e e' : ℕ}
    (h₁ : ∀ s ∈ multiples E V e, ∃ t, (s, t) ∈ partners E.d F.d V (⊤ : c.D.left.Opens))
    (h₂ : ∀ t ∈ multiples F V e', t ∈ E.image F V e ⟨⊤, isAffineOpen_top c.D.left⟩) :
    E.IsLattice F V e e' :=
  ⟨h₁, h₂⟩

end MainEquivalence.RootRatio
