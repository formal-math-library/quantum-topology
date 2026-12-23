import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.TubeFaces

/-!
# The faces of the trace of a surgery sphere do not represent all types

Let a collared sphere `P` in the 3-sphere cut the knot into finitely many gaps, and let the trace
of a surgery sphere be divided into faces that meet each other only in `P`, a corner of a face
being the strip about a gap over a mark. If the corners of a face are joined in it off `P`, they lie
on one side of `P`, and the face gives a connected surface there that each meridian crosses with
the signs of the marks. As the sides are simply connected, some type of the gaps is uniform on
none of the faces with at least two corners.

## Main results

* `Canon.PropertyR.SurgerySphere.not_forall_uniform_face`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere

variable {K : Knot} (S : SurgerySphere K) {J Φ : Type*} [Fintype J] [Finite Φ]
  {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree} (hc : IsOpenEmbedding c)
  (a b : J → ℝ) (Face : Φ → Set SphereThree) (corner : Circle → J → Φ)

include hc in
open Classical in
/-- **Some type is uniform on no face.** If the faces of the trace meet only in the sphere `P` and
the corners of each face in `D`, at least two, are joined in it off `P`, then some type of the gaps
has a constant product with the signs of the marks on the corners of no face in `D`. -/
theorem not_forall_uniform_face (hab : ∀ i, a i < b i) (hlen : ∀ i, b i ≤ a i + 2 * π)
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hin : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 →
      S.tube (Circle.exp s, w) ∉ range fun u => c (u, 0))
    (hgaps : ∀ u, S.tube (u, 0) ∉ range (fun u => c (u, 0)) →
      ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    (hsub : ∀ x, Face x ⊆ S.planar) (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle S.tube))
    (hcover : S.planar ⊆ ⋃ x, Face x)
    (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ range fun u => c (u, 0))
    (hstrip : ∀ u ∈ S.marks, ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ r ∈ Ioo (0 : ℝ) 1,
      S.tube (Circle.exp s, (r : ℂ) * u) ∈ Face (corner u i))
    (D : Set Φ)
    (hjoin : ∀ x ∈ D, ∃ R, IsPreconnected R ∧ R ⊆ Face x \ (range fun u => c (u, 0)) ∧
      ∀ u ∈ S.marks, ∀ i, corner u i = x →
        ∃ s ∈ Ioo (a i) (b i), ∃ r ∈ Ioo (0 : ℝ) 1, S.tube (Circle.exp s, (r : ℂ) * u) ∈ R)
    (htwo : ∀ x ∈ D,
      2 ≤ (((S.marks ×ˢ (Finset.univ : Finset J)).filter fun q => corner q.1 q.2 = x)).card) :
    ¬ ∀ τ : J → ℤˣ, ∃ x ∈ D, ∀ u ∈ S.marks, ∀ u' ∈ S.marks, ∀ i i',
      corner u i = x → corner u' i' = x → S.markSign u * τ i = S.markSign u' * τ i' := by
  have := S.locallyConnectedSpace_planar
  let ang : S.marks × J → ℝ → ℝ := fun q _ => Complex.arg ((q.1 : Circle) : ℂ)
  have hexp : ∀ q s, Circle.exp (ang q s) = (q.1 : Circle) := fun q _ => Circle.exp_arg _
  intro hall
  refine not_forall_uniform_tube_face (h := S.collarHeight) hc a b (fun i => (a i + b i) / 2) Face
    Prod.snd ang (fun q => S.markSign q.1) (fun q => corner q.1 q.2) S.seifert.1.isOpenEmbedding
    S.isOpen_collarDomain (disjoint_left.2 fun _ hx => hx.1) S.continuousOn_collarHeight S.planar_eq
    S.isClosed_planar_union (fun i => ⟨by linarith [hab i], by linarith [hab i]⟩) hlen hdisj hin
    hgaps hsub hclosed hcover hmeet (fun _ => continuousOn_const)
    (fun q s hs r hr => hexp q s ▸ hstrip _ q.1.2 q.2 s hs r hr)
    (fun q q' hg he => Prod.ext (Subtype.ext (by simpa only [hexp] using he)) hg)
    (fun i θ hθ => ?_) (fun q θ₀ hθ₀ => ?_) D (fun x hx => ?_) (fun x hx => ?_) fun τ => ?_
  · exact ⟨(⟨_, (S.tube_mem_planar_iff _ _ (by norm_num)).1 hθ⟩, i), rfl, hexp _ (0 : ℝ)⟩
  · exact S.eventually_meridian_sign q.1.2 (hθ₀.trans (hexp q (0 : ℝ))) _ (by norm_num)
  · obtain ⟨R, hR, hRF, hRc⟩ := hjoin x hx
    exact ⟨R, hR, hRF, fun q hq => by simpa only [hexp] using hRc _ q.1.2 q.2 hq⟩
  · refine (htwo x hx).trans (le_of_eq (Eq.symm ?_))
    exact Finset.card_bij (fun q _ => ((q.1 : Circle), q.2))
      (fun q hq => by simpa using (Finset.mem_filter.1 hq).2)
      (fun q _ q' _ e => Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg Prod.snd e :))
      fun q hq => by
        obtain ⟨hq, hx'⟩ := Finset.mem_filter.1 hq
        exact ⟨(⟨q.1, (Finset.mem_product.1 hq).1⟩, q.2), by simpa using hx', rfl⟩
  · obtain ⟨x, hx, hu⟩ := hall τ
    exact ⟨x, hx, fun q q' hq hq' => hu _ q.1.2 _ q'.1.2 _ _ hq hq'⟩

end Canon.PropertyR.SurgerySphere
