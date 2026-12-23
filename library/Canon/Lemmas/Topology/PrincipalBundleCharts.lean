import Canon.Lemmas.Topology.FiberBundle.PrincipalCharts
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# The two structures of principal bundles

The structures `PrincipalBundle G B` and `PrincipalBundleB G B` differ in the side on which `G` acts:
the right action `p · g` of the first is the left action `g⁻¹ • p` of the second.  For a topological
group both are the principal bundles of Davis and Kirk, fibre bundles with fibre `G` whose structure
group `G` acts by left translations.

* `PrincipalBundleB.ofPrincipalBundle`, `PrincipalBundleB.toPrincipalBundle`: the two structures.
* `PrincipalBundleB.maximal_iff_exists_principalBundleB`: the comparison with the collections of
  charts of the source.
-/

open Bundle MulOpposite

universe u

namespace PrincipalBundleB

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]

/-- A principal bundle on whose total space the group acts from the right. -/
def ofPrincipalBundle (P : PrincipalBundle.{u} G B) : PrincipalBundleB G B :=
  letI : MulAction G P.E := .compHom P.E (MulEquiv.inv' G).toMonoidHom
  { TotalSpace := P.E
    proj := P.proj
    isPrincipalBundle := fun b => by
      obtain ⟨e, hb, he⟩ := P.exists_trivialization b
      refine ⟨e, hb, fun p hp g => ?_⟩
      have hg : P.proj (g • p) = P.proj p := P.proj_smul _ p
      have hs : g • p ∈ e.source := e.mem_source.2 (hg ▸ e.mem_source.1 hp)
      exact ⟨hs, Prod.ext ((e.coe_fst hs).trans (hg.trans (e.coe_fst hp).symm)) (he p hp g⁻¹)⟩ }

variable [IsTopologicalGroup G]

/-- A principal bundle, its group acting on the total space from the right. -/
def toPrincipalBundle (P : PrincipalBundleB G B) : PrincipalBundle G B :=
  letI : MulAction Gᵐᵒᵖ P.TotalSpace := .compHom P.TotalSpace (MulEquiv.inv' G).symm.toMonoidHom
  haveI := P.isPrincipalBundle.continuousSMul
  haveI : ContinuousSMul Gᵐᵒᵖ P.TotalSpace :=
    ⟨(continuous_unop.comp continuous_fst).inv.smul continuous_snd⟩
  { E := P.TotalSpace
    proj := P.proj
    proj_smul := fun _ p => P.isPrincipalBundle.map_smul _ p
    exists_trivialization := fun b => by
      obtain ⟨e, hb, he⟩ := P.isPrincipalBundle b
      refine ⟨e, hb, fun p hp g => ?_⟩
      exact (congrArg Prod.snd (he p hp g⁻¹).2).trans (congrArg ((e p).2 * ·) (inv_inv g)) }

/-- **A principal bundle of the source is one of the library.** Let `G` be a topological group, `q` a
map from a space `E` to `B`, and `𝒜` a set of charts of `q`, that is, of homeomorphisms from
`q⁻¹(U)` to `U × G` over open sets `U` of `B`.  Then `𝒜` makes `q` a fibre bundle with fibre `G` and
structure group `G`, acting by left translations, if and only if there is a principal bundle of the
library with total space `E` and projection `q` for which `𝒜` consists of the charts that carry its
right action `g⁻¹ • p` to right multiplication. -/
theorem maximal_iff_exists_principalBundleB {E : Type u} [TopologicalSpace E] {q : E → B}
    {𝒜 : Set (Trivialization G q)} :
    Maximal (fun 𝒞 : Set (Trivialization G q) => (∀ b, ∃ e ∈ 𝒞, b ∈ e.baseSet) ∧
        (∀ e ∈ 𝒞, ∀ (V : Set B) (hV : IsOpen V), V ⊆ e.baseSet → e.restrOpen V hV ∈ 𝒞) ∧
        ∀ e ∈ 𝒞, ∀ e' ∈ 𝒞, e.baseSet = e'.baseSet →
          ∃ θ : B → G, ContinuousOn θ e.baseSet ∧ ∀ u ∈ e.baseSet, ∀ f : G,
            e'.toOpenPartialHomeomorph.symm (u, f) =
              e.toOpenPartialHomeomorph.symm (u, θ u * f)) 𝒜 ↔
      ∃ (P : PrincipalBundleB.{_, _, u} G B) (i : P.TotalSpace ≃ₜ E), (∀ p, q (i p) = P.proj p) ∧
        𝒜 = {e | ∀ p, i p ∈ e.source → ∀ g : G, (e (i (g⁻¹ • p))).2 = (e (i p)).2 * g} := by
  rw [PrincipalBundle.maximal_iff_exists_principalBundle]
  constructor
  · rintro ⟨P, i, hi, rfl⟩
    refine ⟨ofPrincipalBundle P, i, hi, Set.ext fun e => ?_⟩
    refine forall_congr' fun p => imp_congr_right fun _ => forall_congr' fun g => ?_
    have h : (op g • p : P.E) = op g⁻¹⁻¹ • p := by rw [inv_inv]
    rw [h]
    rfl
  · rintro ⟨P, i, hi, rfl⟩
    exact ⟨P.toPrincipalBundle, i, hi, rfl⟩

end PrincipalBundleB
