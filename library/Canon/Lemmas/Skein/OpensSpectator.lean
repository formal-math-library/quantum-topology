/-
Adding a fixed framed link to the links of a smaller open subset.
-/
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# A spectator link outside an open subset

Let `V ⊆ U` be open subsets of an oriented manifold and `S` a framed link of `U` which does not
meet `V`.  Adding `S` to the framed links of `V` is a homomorphism from the Kauffman bracket
skein module of `V` to that of `U`.  An identity between the classes of framed links of `V`
therefore holds, in `U`, between the classes of the same links with the spectator `S` added.

## Main results

* `Skein.FramedLink.exists_opens_of_image_subset`: a framed link of `U` lying in `V` is a framed
  link of `V`.
* `Skein.FramedLink.exists_union_of_le`: the union of a framed link of `V` with the spectator.
* `Skein.SkeinModule.exists_linearMap_mk_union_of_le`: the homomorphism `[L] ↦ [L ∪ S]`.
* `Skein.SkeinModule.mk_union_eq_of_mk_eq`: `[L₁] = [L₂]` in `V` gives `[L₁ ∪ S] = [L₂ ∪ S]`
  in `U`.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {R : Type*} [CommRing R] {A : Rˣ}

/-- A framed link of an open subset `U` of a manifold whose points lie in the open subset `V`
is, as a set, a framed link of `V`. -/
theorem FramedLink.exists_opens_of_image_subset [T2Space M] {U V : TopologicalSpace.Opens M}
    (L : FramedLink I U) (h : Subtype.val '' (L : Set U) ⊆ (V : Set M)) :
    ∃ K : FramedLink I V, Subtype.val '' (K : Set V) = Subtype.val '' (L : Set U) := by
  obtain ⟨n, b, hb, -, hL⟩ := L.exists_bands_subtype_val
  obtain ⟨b', hb', hbb'⟩ := hb.exists_opens (U := V)
    fun i s t ht => h (hL ▸ ⟨i, s, t, ht, rfl⟩)
  exact ⟨⟨bandSet b', n, b', hb', rfl⟩, (image_val_bandSet hbb').trans hL.symm⟩

/-- The union of a framed link of the open subset `V` with a framed link of `U ⊇ V` which does
not meet `V` is a framed link of `U`. -/
theorem FramedLink.exists_union_of_le [T2Space M] {V U : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (L : FramedLink I V) (S : FramedLink I U)
    (hS : Disjoint (V : Set M) (Subtype.val '' (S : Set U))) :
    ∃ K : FramedLink I U,
      Subtype.val '' (K : Set U) = Subtype.val '' (L : Set V) ∪ Subtype.val '' (S : Set U) := by
  obtain ⟨n, b, hb, hbV, hL⟩ := L.exists_bands_subtype_val
  obtain ⟨m, c, hc, hcU, hSc⟩ := S.exists_bands_subtype_val
  have hd : Disjoint (bandSet b) (bandSet c) := by
    rw [← hL, ← hSc]
    refine hS.mono_left ?_
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  obtain ⟨b', hb', hbb'⟩ := (hb.append hc hd).exists_opens (U := U) fun i s t _ => by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact hVU (hbV i _)
    | right j =>
      rw [Fin.append_right]
      exact hcU j _
  exact ⟨⟨bandSet b', n + m, b', hb', rfl⟩, by
    rw [hL, hSc, ← bandSet_append]
    exact image_val_bandSet hbb'⟩

namespace SkeinModule

/-- **Adding a spectator.**  Let `V ⊆ U` be open subsets of the oriented manifold `M`, with the
restricted orientations, and `S` a framed link of `U` which does not meet `V`.  There is a
linear map from the skein module of `V` to the skein module of `U` which sends the class of
every framed link `L` of `V` to the class of any framed link of `U` whose underlying set is
`L ∪ S`. -/
theorem exists_linearMap_mk_union_of_le [T2Space M] (o : Manifold.Orientation I M)
    {V U : TopologicalSpace.Opens M} (hVU : V ≤ U) (S : FramedLink I U)
    (hS : Disjoint (V : Set M) (Subtype.val '' (S : Set U))) :
    ∃ W : SkeinModule (o.restrictOpens V) R A →ₗ[R] SkeinModule (o.restrictOpens U) R A,
      ∀ (L : FramedLink I V) (K : FramedLink I U),
        Subtype.val '' (K : Set U) = Subtype.val '' (L : Set V) ∪ Subtype.val '' (S : Set U) →
        W (mk (o.restrictOpens V) R A L) = mk (o.restrictOpens U) R A K := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hj : ContMDiff I I ∞ (TopologicalSpace.Opens.inclusion hVU) := contMDiff_inclusion hVU
  have hinj : Injective (TopologicalSpace.Opens.inclusion hVU) := inclusion_injective hVU
  have ho : (o.restrictOpens V).Preserves (o.restrictOpens U)
      (TopologicalSpace.Opens.inclusion hVU) :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := id) (fun _ => rfl)
      (fun v => (hj v).mdifferentiableAt (by simp)) (fun _ _ => mdifferentiableAt_id)
      (fun x _ => o.preservesAt_id x)
  have hdisj : Disjoint (range (TopologicalSpace.Opens.inclusion hVU)) (S : Set U) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ hv
    exact Set.disjoint_left.1 hS v.2 ⟨_, hv, rfl⟩
  refine ⟨unionRight (o.restrictOpens V) (o.restrictOpens U) R A
    (TopologicalSpace.Opens.inclusion hVU) S, fun L K hK => ?_⟩
  refine unionRight_mk_of_coe_eq hj hinj ho hdisj ?_
  apply Subtype.val_injective.image_injective
  rw [hK, image_union, image_image]

/-- **An identity of classes with a spectator.**  Let `V ⊆ U` be open subsets of the oriented
manifold `M` and `S` a framed link of `U` which does not meet `V`.  If two framed links of `V`
have the same class in the skein module of `V`, the framed links of `U` obtained by adding `S`
have the same class in the skein module of `U`. -/
theorem mk_union_eq_of_mk_eq [T2Space M] (o : Manifold.Orientation I M)
    {V U : TopologicalSpace.Opens M} (hVU : V ≤ U) (S : FramedLink I U)
    (hS : Disjoint (V : Set M) (Subtype.val '' (S : Set U))) {L₁ L₂ : FramedLink I V}
    (h : mk (o.restrictOpens V) R A L₁ = mk (o.restrictOpens V) R A L₂)
    {K₁ K₂ : FramedLink I U}
    (h₁ : Subtype.val '' (K₁ : Set U) =
      Subtype.val '' (L₁ : Set V) ∪ Subtype.val '' (S : Set U))
    (h₂ : Subtype.val '' (K₂ : Set U) =
      Subtype.val '' (L₂ : Set V) ∪ Subtype.val '' (S : Set U)) :
    mk (o.restrictOpens U) R A K₁ = mk (o.restrictOpens U) R A K₂ := by
  obtain ⟨W, hW⟩ := exists_linearMap_mk_union_of_le (R := R) (A := A) o hVU S hS
  rw [← hW L₁ K₁ h₁, h, hW L₂ K₂ h₂]

end SkeinModule

end Skein
