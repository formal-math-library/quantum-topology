import Canon.Other.Proofs.Lemmas.Algebra.Homology.FreeComplexDual
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cochain classes of elementwise complexes

The cocycles and coboundaries of an elementwise complex with values in an abelian group, and the
isomorphism on their classes given by a map of free complexes that is one on homology.
-/

noncomputable section

namespace Canon

namespace ElementComplex

variable {S C : ElementComplex} {G : Type} [AddCommGroup G] {n : ℕ}

variable (C G n) in
/-- The homomorphisms in a degree that vanish on boundaries. -/
def cocycles : AddSubgroup (C.X n →+ G) :=
  (AddMonoidHom.compHom' (P := G) (C.d (n + 1) n)).ker

variable (C G n) in
/-- The homomorphisms in a degree that factor through the differential. -/
def coboundaries : AddSubgroup (C.X n →+ G) :=
  (AddMonoidHom.compHom' (P := G) (C.d n (n - 1))).range

theorem mem_cocycles {f : C.X n →+ G} :
    f ∈ C.cocycles G n ↔ ∀ b, f (C.d (n + 1) n b) = 0 :=
  DFunLike.ext_iff

theorem mem_coboundaries {f : C.X n →+ G} :
    f ∈ C.coboundaries G n ↔ ∃ a : C.X (n - 1) →+ G, f = a.comp (C.d n (n - 1)) :=
  exists_congr fun _ => eq_comm

variable (C G n) in
/-- The cocycles modulo the coboundaries. -/
abbrev CochainClasses : Type :=
  C.cocycles G n ⧸ (C.coboundaries G n).addSubgroupOf (C.cocycles G n)

theorem Hom.comp_mem_cocycles (Φ : Hom S C) {f : C.X n →+ G} (hf : f ∈ C.cocycles G n) :
    f.comp (Φ.f n) ∈ S.cocycles G n :=
  mem_cocycles.2 fun b => by rw [AddMonoidHom.comp_apply, Φ.comm, mem_cocycles.1 hf]

/-- A cocycle pulled back along a chain map, as a class. -/
def Hom.classesMap (Φ : Hom S C) : C.cocycles G n →+ S.CochainClasses G n :=
  (QuotientAddGroup.mk' _).comp
    (((AddMonoidHom.compHom' (P := G) (Φ.f n)).comp (C.cocycles G n).subtype).codRestrict
      (S.cocycles G n) fun f => Φ.comp_mem_cocycles f.2)

variable {Φ : Hom S C} [Subsingleton (S.X 0)]

theorem Hom.IsHomologyIso.classesMap_surjective (hΦ : Φ.IsHomologyIso) (hS : IsFree S)
    (hC : IsFree C) : Function.Surjective (Φ.classesMap (G := G) (n := n)) := fun c => by
  obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientAddGroup.mk'_surjective _ c
  obtain ⟨f, b, hf, hb⟩ := hΦ.exists_cocycle hS hC n g (mem_cocycles.1 hg)
  refine ⟨⟨f, mem_cocycles.2 hf⟩, QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
  exact mem_coboundaries.2 ⟨b, AddMonoidHom.ext fun s =>
    sub_eq_of_eq_add' (hb s)⟩

theorem Hom.IsHomologyIso.ker_classesMap (hΦ : Φ.IsHomologyIso) (hS : IsFree S) (hC : IsFree C) :
    (Φ.classesMap (G := G) (n := n)).ker =
      (C.coboundaries G n).addSubgroupOf (C.cocycles G n) := by
  ext ⟨f, hf⟩
  rw [AddMonoidHom.mem_ker, Hom.classesMap, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
  constructor <;> intro h
  · obtain ⟨g, hg⟩ := mem_coboundaries.1 h
    exact mem_coboundaries.2
      (hΦ.exists_eq_comp_d hS hC n f (mem_cocycles.1 hf) g fun s => DFunLike.congr_fun hg s)
  · obtain ⟨a, ha⟩ := mem_coboundaries.1 h
    refine mem_coboundaries.2 ⟨a.comp (Φ.f (n - 1)), AddMonoidHom.ext fun s => ?_⟩
    show f (Φ.f n s) = a (Φ.f (n - 1) (S.d n (n - 1) s))
    rw [Φ.comm, show f = a.comp (C.d n (n - 1)) from ha]
    rfl

/-- An isomorphism on homology of free complexes is one on cochain classes. -/
def Hom.IsHomologyIso.classesEquiv (hΦ : Φ.IsHomologyIso) (hS : IsFree S) (hC : IsFree C)
    (G : Type) [AddCommGroup G] (n : ℕ) : C.CochainClasses G n ≃+ S.CochainClasses G n :=
  (QuotientAddGroup.quotientAddEquivOfEq (hΦ.ker_classesMap hS hC).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (hΦ.classesMap_surjective hS hC))

end ElementComplex

end Canon

end
