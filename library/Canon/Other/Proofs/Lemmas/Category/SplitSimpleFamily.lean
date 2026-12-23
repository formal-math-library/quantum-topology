import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Split families of simple objects

In the ind-completion of a finite semisimple category a split family of simple objects lists each
class of simple objects once, each simple having only scalar endomorphisms, as over an
algebraically closed field. We show that a cocontinuous linear functor out of such a category is
determined by its values on the family: a morphism out of one of its values is a compatible family
of linear maps on the morphisms out of the simples.
-/

universe w v u u'

namespace Canon

open CategoryTheory Limits

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]

/-- A family of simple objects with scalar endomorphisms, no morphisms between different members,
containing every simple object up to isomorphism. -/
structure IsSplitSimpleFamily {ι : Type} (r : ι → M) : Prop where
  /-- The members are simple. -/
  simple : ∀ i, Simple (r i)
  /-- Their endomorphisms are scalars. -/
  hasScalarEnd : ∀ i, HasScalarEnd_o k (r i)
  /-- Different members have no morphisms between them. -/
  hom_eq_zero : ∀ i j, i ≠ j → ∀ f : r i ⟶ r j, f = 0
  /-- Every simple object is isomorphic to a member. -/
  exists_iso : ∀ S, Simple S → ∃ i, Nonempty (r i ≅ S)

/-- Over an algebraically closed field the simple objects form a split family. -/
theorem exists_isSplitSimpleFamily [IsAlgClosed k] [IsIndFiniteSemisimple k M] :
    ∃ (ι : Type) (_ : Finite ι) (r : ι → M), IsSplitSimpleFamily k r := by
  have := IsIndFiniteSemisimple.finite_simpleClass (k := k) (M := M)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (SimpleClass M)
  refine ⟨Fin m, inferInstance, fun s ↦ (e.symm s).rep, fun s ↦ inferInstance, fun s ↦ ?_,
    fun i j hij f ↦ ?_,
    fun S hS ↦ ⟨e (SimpleClass.mk S), by
      simpa using IsIndFiniteSemisimple.nonempty_iso_rep S⟩⟩
  · have := IsIndFiniteSemisimple.finiteDimensional_hom (k := k) (e.symm s).rep (e.symm s).rep
      inferInstance inferInstance
    exact HasScalarEnd_o.of_finrank k (finrank_endomorphism_simple_eq_one k _)
  · by_contra hf
    have := isIso_of_hom_simple hf
    refine hij (e.symm.injective ?_)
    exact SimpleClass.eq_of_iso (asIso f)

namespace IsSplitSimpleFamily

variable {k} {ι : Type} {r : ι → M} (hr : IsSplitSimpleFamily k r) [IsIndFiniteSemisimple k M]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L] {G : M ⥤ L}

include hr

omit [IsIndFiniteSemisimple k M] in
/-- A family of linear maps given on the morphisms out of the simples is natural for the
morphisms between the simples. -/
theorem map_comp_eq (hG : IsCocontinuousLinear k G) {X : M} {Y : L}
    (φ : ∀ i, (r i ⟶ X) →ₗ[k] (G.obj (r i) ⟶ Y)) {i j : ι} (q : r i ⟶ r j) (x : r j ⟶ X) :
    G.map q ≫ φ j x = φ i (q ≫ x) := by
  obtain ⟨_, _, _⟩ := hG
  by_cases h : i = j
  · subst h
    have := hr.hasScalarEnd i
    rw [← endScalar_smul_id (k := k) q, G.map_smul, Linear.smul_comp, Linear.smul_comp, map_smul,
      G.map_id, Category.id_comp, Category.id_comp]
  · rw [hr.hom_eq_zero i j h q]
    simp

/-- A morphism out of the value of a cocontinuous linear functor is the same as a family of
linear maps on the morphisms out of the simples. -/
theorem existsUnique_desc (hG : IsCocontinuousLinear k G) (X : M) (Y : L)
    (φ : ∀ i, (r i ⟶ X) →ₗ[k] (G.obj (r i) ⟶ Y)) :
    ∃! h : G.obj X ⟶ Y, ∀ i g, G.map g ≫ h = φ i g := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := M)
  have := IsIndFiniteSemisimple.hasColimits k (M := M)
  obtain ⟨κ, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) X
  choose σ e using fun b ↦ hr.exists_iso _ (hf b)
  have e' : ∀ b, r (σ b) ≅ f b := fun b ↦ (e b).some
  obtain ⟨_, _, _⟩ := hG
  let hGc := isColimitCofanMkObjOfIsColimit G f _ (Cofan.IsColimit.mk _
    (fun s ↦ Cofan.IsColimit.desc hc s.inj) (fun s b ↦ Cofan.IsColimit.fac hc _ b)
    fun s m hm ↦ Cofan.IsColimit.hom_ext hc _ _ fun b ↦ by simpa using hm b :
      IsColimit (Cofan.mk c.pt c.inj))
  let comp : ∀ b, G.obj (f b) ⟶ Y := fun b ↦
    G.map (e' b).inv ≫ φ (σ b) ((e' b).hom ≫ c.inj b ≫ a.hom)
  have hcomp : ∀ {i} (b : κ) (q : r i ⟶ f b), G.map q ≫ comp b = φ i (q ≫ c.inj b ≫ a.hom) := by
    intro i b q
    have hφ := hr.map_comp_eq ⟨‹_›, ‹_›, ‹_›⟩ φ (q ≫ (e' b).inv)
      ((e' b).hom ≫ c.inj b ≫ a.hom)
    simp only [G.map_comp, Category.assoc, Iso.inv_hom_id_assoc] at hφ
    exact hφ
  let h₀ : G.obj c.pt ⟶ Y := Cofan.IsColimit.desc hGc comp
  have hh₀ : ∀ b, G.map (c.inj b) ≫ h₀ = comp b := fun b ↦ Cofan.IsColimit.fac hGc _ b
  refine ⟨G.map a.inv ≫ h₀, fun i g ↦ ?_, fun h hh ↦ ?_⟩
  · have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hr.simple i)
    obtain ⟨s, hs⟩ := exists_finset_eq_sum_cofanProj hc (g ≫ a.inv)
    rw [← G.map_comp_assoc, hs, G.map_sum, Preadditive.sum_comp]
    conv_rhs => rw [show g = (g ≫ a.inv) ≫ a.hom by simp, hs, Preadditive.sum_comp, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Category.assoc (g ≫ a.inv), G.map_comp, Category.assoc, hh₀, hcomp]
    simp only [Category.assoc]
  · rw [← cancel_epi (G.map a.hom), ← G.map_comp_assoc, a.hom_inv_id, G.map_id,
      Category.id_comp]
    refine Cofan.IsColimit.hom_ext hGc _ _ fun b ↦ ?_
    change G.map (c.inj b) ≫ G.map a.hom ≫ h = G.map (c.inj b) ≫ h₀
    rw [hh₀, ← G.map_comp_assoc]
    simp only [comp]
    rw [← hh, ← G.map_comp_assoc, Iso.inv_hom_id_assoc]

/-- Morphisms out of the value of a cocontinuous linear functor agree if they agree after every
morphism out of a member of the family. -/
theorem hom_ext (hG : IsCocontinuousLinear k G) {X : M} {Y : L} {h h' : G.obj X ⟶ Y}
    (e : ∀ (i : ι) (g : r i ⟶ X), G.map g ≫ h = G.map g ≫ h') : h = h' := by
  obtain ⟨_, _, _⟩ := hG
  obtain ⟨x, -, hx⟩ := hr.existsUnique_desc ⟨‹_›, ‹_›, ‹_›⟩ X Y
    fun i ↦ Linear.rightComp k (G.obj (r i)) h ∘ₗ G.mapLinearMap k
  exact (hx h fun i g ↦ rfl).trans (hx h' fun i g ↦ (e i g).symm).symm

end IsSplitSimpleFamily

end Canon
