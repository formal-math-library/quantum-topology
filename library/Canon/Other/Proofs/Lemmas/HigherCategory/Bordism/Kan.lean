import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Reindex
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.IsoInvariance

/-!
# The spaces of bordisms are Kan complexes

Families of bordisms glue along finite closed covers of the simplex, as the case of equal
dimension and number of directions of the gluing of families of bordisms of any dimension.

## Main results

* `Canon.Bordism.BordismFamily.exists_glue`: gluing of families of bordisms.
* `Canon.kanComplex_pBord`: the values of `PBord n` are Kan complexes.
-/

open CategoryTheory Opposite Simplicial Set

namespace Canon.Bordism

variable {n m l l' : ℕ} {k : Fin n → ℕ} {a b : SimplexCategory}

namespace BordismFamily

/-- A family of bordisms of dimension `n` as a family of bordisms. -/
def ofOfDim (σ : BordismFamilyOfDim n n m k l) : BordismFamily n m k l :=
  ⟨σ.intervals, σ.part, fun β ↦
    let h := σ.isBordismFamily β
    ⟨h.mem_box, h.exists_chart, h.isClosed, h.proper, h.bounded, h.submersive⟩, σ.disjoint⟩

/-- Pulling a family back along a map of simplices takes the preimage of each part. -/
theorem mem_reindex_part_iff (σ : BordismFamily n m k b.len) (f : a ⟶ b) {β : Fin m}
    {p : Point n a.len} :
    p ∈ (σ.reindex some (fun _ ↦ OrderHom.id) f).part β ↔
      (p.1, TopologicalSimplex.map f p.2) ∈ σ.part β :=
  σ.toOfDim.mem_reindex_part_iff f

/-- Two families have the same member over a pair of parameters. -/
def SameMember (σ : BordismFamily n m k l) (s : TopologicalSimplex l)
    (σ' : BordismFamily n m k l') (s' : TopologicalSimplex l') : Prop :=
  σ.toOfDim.SameMember s σ'.toOfDim s'

theorem SameMember.symm {σ : BordismFamily n m k l} {s : TopologicalSimplex l}
    {σ' : BordismFamily n m k l'} {s' : TopologicalSimplex l'} (h : σ.SameMember s σ' s') :
    σ'.SameMember s' σ s :=
  BordismFamilyOfDim.SameMember.symm h

theorem SameMember.trans {l'' : ℕ} {σ : BordismFamily n m k l} {s : TopologicalSimplex l}
    {σ' : BordismFamily n m k l'} {s' : TopologicalSimplex l'} {σ'' : BordismFamily n m k l''}
    {s'' : TopologicalSimplex l''} (h : σ.SameMember s σ' s') (h' : σ'.SameMember s' σ'' s'') :
    σ.SameMember s σ'' s'' :=
  BordismFamilyOfDim.SameMember.trans h h'

theorem sameMember_reindex (σ : BordismFamily n m k b.len) (f : a ⟶ b)
    (s : TopologicalSimplex a.len) :
    (σ.reindex some (fun _ ↦ OrderHom.id) f).SameMember s σ (TopologicalSimplex.map f s) :=
  σ.toOfDim.sameMember_reindex f s

/-- Families with the same members are equal. -/
theorem eq_of_sameMember {σ σ' : BordismFamily n m k l} (h : ∀ s, σ.SameMember s σ' s) :
    σ = σ' :=
  congrArg ofOfDim (BordismFamilyOfDim.eq_of_sameMember h)

theorem SameMember.mem_total_iff {σ : BordismFamily n m k l} {s : TopologicalSimplex l}
    {σ' : BordismFamily n m k l'} {s' : TopologicalSimplex l'} (h : σ.SameMember s σ' s')
    (e : Ambient n) : (e, s) ∈ σ.total ↔ (e, s') ∈ σ'.total :=
  BordismFamilyOfDim.SameMember.mem_total_iff h e

theorem SameMember.verticalTangent_total {σ : BordismFamily n m k l} {s : TopologicalSimplex l}
    {σ' : BordismFamily n m k l'} {s' : TopologicalSimplex l'} (h : σ.SameMember s σ' s')
    (e : Ambient n) : verticalTangent σ.total (e, s) = verticalTangent σ'.total (e, s') :=
  BordismFamilyOfDim.SameMember.verticalTangent_total h e

variable {ι : Type*} [Finite ι] {C : ι → Set (TopologicalSimplex l')}

/-- Families of bordisms given on the members of a finite closed cover of a simplex, with the same
members on overlaps, glue. -/
theorem exists_glue (hC : ∀ j, IsClosed (C j)) (hcov : ∀ x, ∃ j, x ∈ C j)
    (r : ∀ j, C(C j, TopologicalSimplex l)) (σ : ι → BordismFamily n m k l)
    (hagree : ∀ j j' x (h : x ∈ C j) (h' : x ∈ C j'),
      (σ j).SameMember (r j ⟨x, h⟩) (σ j') (r j' ⟨x, h'⟩)) :
    ∃ τ : BordismFamily n m k l', ∀ j (x : C j), τ.SameMember x (σ j) (r j x) := by
  obtain ⟨τ, hτ⟩ := BordismFamilyOfDim.exists_glue hC hcov r (fun j ↦ (σ j).toOfDim) hagree
  exact ⟨ofOfDim τ, hτ⟩

end BordismFamily

namespace StructuredFamily

/-- Equal framed families have equal framing vectors. -/
theorem vec_congr {s s' : StructuredFamily (framingStructure n) m k a} (h : s = s')
    (p : Point n a.len) (hp : p ∈ s.family.total) (hp' : p ∈ s'.family.total) :
    (s.str : Framing s.family.total).vec ⟨p, hp⟩ =
      (s'.str : Framing s'.family.total).vec ⟨p, hp'⟩ := by
  subst h
  rfl

/-- Framed families with the same family and the same vectors are equal. -/
theorem eq_of_vec_eq {s s' : StructuredFamily (framingStructure n) m k a}
    (h : s.family = s'.family)
    (hv : ∀ p (hp : p ∈ s.family.total) (hp' : p ∈ s'.family.total),
      (s.str : Framing s.family.total).vec ⟨p, hp⟩ =
        (s'.str : Framing s'.family.total).vec ⟨p, hp'⟩) :
    s = s' := by
  obtain ⟨σ, φ⟩ := s
  obtain ⟨σ', φ'⟩ := s'
  obtain rfl : σ = σ' := h
  exact congrArg (Sigma.mk σ) (Framing.ext (funext fun p ↦ hv p.1 p.2 p.2))

/-- Two framed families have the same member, framed alike, over a pair of parameters. -/
def SameMember (x : StructuredFamily (framingStructure n) m k a) (s : TopologicalSimplex a.len)
    (y : StructuredFamily (framingStructure n) m k b) (s' : TopologicalSimplex b.len) : Prop :=
  x.family.SameMember s y.family s' ∧ ∀ e (he : (e, s) ∈ x.family.total)
    (he' : (e, s') ∈ y.family.total),
    (x.str : Framing x.family.total).vec ⟨_, he⟩ = (y.str : Framing y.family.total).vec ⟨_, he'⟩

variable {x : StructuredFamily (framingStructure n) m k a} {s : TopologicalSimplex a.len}
  {y : StructuredFamily (framingStructure n) m k b} {s' : TopologicalSimplex b.len}

theorem SameMember.symm (h : x.SameMember s y s') : y.SameMember s' x s :=
  ⟨h.1.symm, fun e he he' ↦ (h.2 e he' he).symm⟩

theorem SameMember.trans {c : SimplexCategory} {z : StructuredFamily (framingStructure n) m k c}
    {s'' : TopologicalSimplex c.len} (h : x.SameMember s y s') (h' : y.SameMember s' z s'') :
    x.SameMember s z s'' :=
  ⟨h.1.trans h'.1, fun e he he' ↦ (h.2 e he ((h.1.mem_total_iff e).1 he)).trans (h'.2 e _ he')⟩

theorem sameMember_reindex (y : StructuredFamily (framingStructure n) m k b) (f : a ⟶ b)
    (s : TopologicalSimplex a.len) :
    (y.reindex some (fun _ ↦ OrderHom.id) f).SameMember s y (TopologicalSimplex.map f s) :=
  ⟨BordismFamily.sameMember_reindex y.family f s, fun _ _ _ ↦ rfl⟩

/-- Framed families with the same members, framed alike, are equal. -/
theorem eq_of_sameMember {x y : StructuredFamily (framingStructure n) m k a}
    (h : ∀ s, x.SameMember s y s) : x = y :=
  eq_of_vec_eq (BordismFamily.eq_of_sameMember fun s ↦ (h s).1)
    fun p hp hp' ↦ (h p.2).2 p.1 hp hp'

end StructuredFamily

end Canon.Bordism

namespace Canon

open Bordism

variable {n : ℕ}

/-- The values of the bordism Gamma-space are Kan complexes. -/
theorem kanComplex_pBord (A : SegalGamma × (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex ((PBord n).obj A) :=
  have := kanComplex_pBordOfDim n A
  kanComplex_of_iso (show (PBordOfDim n n).obj A ≅ (PBord n).obj A from
    NatIso.ofComponents (fun _ ↦
      { hom := ↾BordismFamily.ofOfDim, inv := ↾BordismFamily.toOfDim }) fun _ ↦ rfl)

end Canon
