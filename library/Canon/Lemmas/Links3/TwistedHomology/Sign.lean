/-
When a class of twisted chains differs from its negative.
-/
import Canon.Lemmas.Links3.TwistedHomology.Chain

/-!
# Signs of twisted chains

A linear form on the coefficients that is invariant under the group gives a linear form on the
twisted chains.  So the class of `x ⊗ a` differs from its negative if an invariant form takes the
value `1` at `a` and `-1 ≠ 1` in the ring of scalars
(`Published3.TwistedHomology.neg_twistedChain_ne`). -/

universe u

open CategoryTheory Opposite Simplicial

namespace Published3.TwistedHomology

variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}
  {L : SimplicialObject (Action (Type u) G)}

/-- The class of `x ⊗ a` is not its own negative if some invariant linear form takes the value `1`
at `a` and `-1 ≠ 1`. -/
theorem neg_twistedChain_ne (v : A.V →ₗ[k] k) (hv : ∀ g a, v (A.ρ g a) = v a) (h : (-1 : k) ≠ 1)
    {n : ℕ} (x : (L.obj (op ⦋n⦌)).V) {a : A.V} (ha : v a = 1) :
    -twistedChain A L n x a ≠ twistedChain A L n x a := by
  intro he
  have h1 := twistedChainsLift_twistedChain (A := A) (L := L) (n := n) (fun _ => v)
    (fun g _ a => hv g a) x a
  have h2 := congrArg (twistedChainsLift (A := A) (L := L) (n := n) (fun _ => v)
    fun g _ a => hv g a) he
  rw [map_neg, h1, ha] at h2
  exact h h2

/-- An isomorphism of modules that sends `c` both to `d` and to `-d` shows that `c` is its own
negative. -/
theorem neg_eq_of_hom_eq {C D : ChainComplex (ModuleCat.{u} k) ℕ} (e : C ≅ D) {n : ℕ} {c : C.X n}
    {d : D.X n} (h : e.hom.f n c = d) (h' : e.hom.f n c = -d) : -c = c := by
  have h1 (y : C.X n) : e.inv.f n (e.hom.f n y) = y :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.f n) e.hom_inv_id) y
  rw [← h1 (-c), map_neg, h', neg_neg, ← h, h1]

end Published3.TwistedHomology
