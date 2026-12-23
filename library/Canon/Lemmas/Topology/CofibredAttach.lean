/-
Cofibred subsets: transitivity and attaching spaces.
-/
import Canon.Lemmas.Topology.Cofibred
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Cofibred subsets: transitivity and attaching

A cofibred subset of a cofibred subset is cofibred, and a subset `B` of a space that is obtained
from `B` by attaching a space `D` along a cofibred subset of `D` is cofibred.  Together these
give the cofibred property of a subcomplex built by attaching cells one after another.

## Main results

* `Topology.exists_lift`, `Topology.exists_lift_prod`: a map or a homotopy that is constant on
  the fibres of a quotient map descends along the quotient map.
* `Topology.Cofibred.trans`: a cofibred subset of a cofibred subset.
* `Topology.Cofibred.of_attach`: a space with a space attached along a cofibred subset.
-/

open unitInterval Set Topology

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- A map that is constant on the fibres of a quotient map `q : Z → Y` descends to `Y`. -/
theorem exists_lift {Z Y W : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace W] {q : Z → Y} (hq : IsQuotientMap q) (G : C(Z, W))
    (hG : ∀ z z', q z = q z' → G z = G z') : ∃ g : C(Y, W), ∀ z, g (q z) = G z := by
  have hg : ∀ z, G (Function.surjInv hq.surjective (q z)) = G z := fun z =>
    hG _ _ (Function.surjInv_eq hq.surjective (q z))
  refine ⟨⟨fun y => G (Function.surjInv hq.surjective y), hq.continuous_iff.2 ?_⟩, hg⟩
  have e : (fun y => G (Function.surjInv hq.surjective y)) ∘ q = G := by
    funext z
    exact hg z
  rw [e]
  exact G.continuous

/-- Let `q : Z → Y` be a quotient map and let `T` be locally compact.  A map `G` on `Z × T` whose
values depend only on the image of the first coordinate in `Y` descends to a map on `Y × T`. -/
theorem exists_lift_prod {Z Y T W : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [TopologicalSpace T] [TopologicalSpace W] [LocallyCompactSpace T] {q : Z → Y}
    (hq : IsQuotientMap q) (G : C(Z × T, W))
    (hG : ∀ z z' t, q z = q z' → G (z, t) = G (z', t)) :
    ∃ g : C(Y × T, W), ∀ z t, g (q z, t) = G (z, t) := by
  have hg : ∀ z t, G (Function.surjInv hq.surjective (q z), t) = G (z, t) := fun z t =>
    hG _ _ t (Function.surjInv_eq hq.surjective (q z))
  refine ⟨⟨fun p => G (Function.surjInv hq.surjective p.1, p.2),
    hq.continuous_lift_prod_left ?_⟩, hg⟩
  have e : (fun p : Z × T => G (Function.surjInv hq.surjective (q p.1), p.2)) = G := by
    funext p
    exact hg p.1 p.2
  rw [e]
  exact G.continuous

/-- **Transitivity.**  If `B` is cofibred in `X` and the subset `A` of `B` is cofibred in `B`,
then `A` is cofibred in `X`. -/
theorem Cofibred.trans {A B : Set X} (hB : Cofibred B)
    (hA : Cofibred (Subtype.val ⁻¹' A : Set B)) (hAB : A ⊆ B) : Cofibred A := by
  obtain ⟨r, hr, hr0, hrA⟩ := hA.exists_retraction
  have hAc : IsClosed A := by
    have h := hB.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hA.isClosed
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAB] at h
  -- extend the retraction of `B × [0, 1]` to `X × [0, 1]`
  obtain ⟨G, hG0, hGB, hGr⟩ := hB.exists_extension
    (⟨fun x => (x, 0), by fun_prop⟩ : C(X, X × I))
    (⟨fun p => (((r p).1 : X), (r p).2), by fun_prop⟩ : C(B × I, X × I))
    (fun b => by
      change (((r (b, 0)).1 : X), (r (b, 0)).2) = ((b : X), 0)
      rw [hr0])
  refine cofibred_of_retraction hAc G (fun p => ?_) hG0 (fun a ha t => ?_)
  · rcases hGr p with ⟨x, hx⟩ | ⟨b, t, hbt⟩
    · rw [hx]
      exact Or.inl rfl
    · rw [hbt]
      exact hr (b, t)
  · have h1 := hGB ⟨a, hAB ha⟩ t
    have h2 := hrA ⟨a, hAB ha⟩ ha t
    rw [h1]
    change (((r (⟨a, hAB ha⟩, t)).1 : X), (r (⟨a, hAB ha⟩, t)).2) = (a, t)
    rw [h2]

/-- **Attaching.**  Let `B` be a subset of `X` and let `π : D → X` be a map such that `X` is the
quotient of the disjoint union of `B` and `D` by the inclusion of `B` and `π`.  Suppose that the
preimage of `B` under `π` is a cofibred subset `S` of `D` and that `π` is injective outside `S`.
Then `B` is cofibred in `X`. -/
theorem Cofibred.of_attach {D : Type*} [TopologicalSpace D] {S : Set D} (hS : Cofibred S)
    {B : Set X} (π : C(D, X))
    (hq : IsQuotientMap (Sum.elim (Subtype.val : B → X) π)) (hπS : ∀ d, π d ∈ B ↔ d ∈ S)
    (hinj : ∀ d d', π d = π d' → d = d' ∨ (d ∈ S ∧ d' ∈ S)) : Cofibred B := by
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := hS
  -- the function and the homotopy on the disjoint union
  let U : C(B ⊕ D, I) := ⟨Sum.elim (fun _ => 0) u, continuous_const.sumElim u.continuous⟩
  let G : C((B ⊕ D) × I, X) :=
    ⟨fun p => Sum.elim (fun p : B × I => (p.1 : X)) (fun p : D × I => π (h p))
      (Homeomorph.sumProdDistrib p), by fun_prop⟩
  have hUl : ∀ b : B, U (Sum.inl b) = 0 := fun _ => rfl
  have hUr : ∀ d : D, U (Sum.inr d) = u d := fun _ => rfl
  have hGl : ∀ (b : B) (t : I), G (Sum.inl b, t) = b := fun _ _ => rfl
  have hGr : ∀ (d : D) (t : I), G (Sum.inr d, t) = π (h (d, t)) := fun _ _ => rfl
  have hfibre : ∀ z z', Sum.elim (Subtype.val : B → X) π z = Sum.elim (Subtype.val : B → X) π z' →
      U z = U z' ∧ ∀ t, G (z, t) = G (z', t) := by
    rintro (b | d) (b' | d') hzz
    · have e : b = b' := Subtype.ext hzz
      subst e
      exact ⟨rfl, fun _ => rfl⟩
    · have hzz' : (b : X) = π d' := hzz
      have hd' : d' ∈ S := (hπS d').1 (hzz' ▸ b.2)
      refine ⟨?_, fun t => ?_⟩
      · rw [hUl, hUr, (hu d').2 hd']
      · rw [hGl, hGr, hfix d' hd', hzz']
    · have hzz' : π d = (b' : X) := hzz
      have hd : d ∈ S := (hπS d).1 (hzz' ▸ b'.2)
      refine ⟨?_, fun t => ?_⟩
      · rw [hUl, hUr, (hu d).2 hd]
      · rw [hGl, hGr, hfix d hd, hzz']
    · have hzz' : π d = π d' := hzz
      rcases hinj d d' hzz' with e | ⟨hd, hd'⟩
      · subst e
        exact ⟨rfl, fun _ => rfl⟩
      · refine ⟨?_, fun t => ?_⟩
        · rw [hUr, hUr, (hu d).2 hd, (hu d').2 hd']
        · rw [hGr, hGr, hfix d hd, hfix d' hd', hzz']
  obtain ⟨g, hg⟩ := exists_lift_prod hq G fun z z' t hzz => (hfibre z z' hzz).2 t
  obtain ⟨v, hv⟩ := exists_lift hq U fun z z' hzz => (hfibre z z' hzz).1
  refine ⟨v, g, fun x => ?_, fun b hb t => ?_, fun x => ?_, fun x t hxt => ?_⟩
  · obtain ⟨z, rfl⟩ := hq.surjective x
    rw [hg]
    rcases z with b | d
    · rfl
    · change π (h (d, 0)) = π d
      rw [h0]
  · exact hg (Sum.inl ⟨b, hb⟩) t
  · obtain ⟨z, rfl⟩ := hq.surjective x
    rw [hv]
    rcases z with b | d
    · exact ⟨fun _ => b.2, fun _ => rfl⟩
    · exact (hu d).trans (hπS d).symm
  · obtain ⟨z, rfl⟩ := hq.surjective x
    rw [hg]
    rw [hv] at hxt
    rcases z with b | d
    · exact b.2
    · exact (hπS _).2 (hmem d t hxt)

end Topology
