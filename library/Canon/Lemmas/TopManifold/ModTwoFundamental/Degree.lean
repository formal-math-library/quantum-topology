/-
The degree modulo two of a map of closed manifolds as a number of points.
-/
import Canon.Lemmas.TopManifold.ModTwoFundamental.ChainValues

/-!
# The degree modulo two

A fundamental chain modulo two of a closed manifold is mapped to a chain on which a local cocycle at
a point has as its value the number of the points of the fibre modulo two, if the map is an open
embedding near each of them.

## Main results

* `TopManifold.linearCombination_push_eq_ncard`
-/

open AlgebraicTopology Set Topology

noncomputable section

namespace TopManifold

variable {F S : Type} [TopologicalSpace F] [TopologicalSpace S] {n : ℕ}

/-- **The degree modulo two.**  Let `b` be a chain of a closed manifold `F` with local classes
modulo two different from zero, and let the map `g` be an open embedding near each point over the
interior point `p`.  Then a local cocycle at `p` modulo two which is not exact has the number of
these points as its value on the image of `b`. -/
theorem linearCombination_push_eq_ncard [CompactSpace F] (hF : IsTopologicalManifold (n + 1) F)
    (hFb : ∀ x, x ∉ boundary (n + 1) F) (hS : IsTopologicalManifold (n + 1) S) {p : S}
    (hp : p ∉ boundary (n + 1) S) {θ : singularCochain S (ZMod 2) (n + 1)}
    (hθ : θ ∈ relativeCocycles (ZMod 2) S (ZMod 2) {p}ᶜ (n + 1))
    (hn : θ ∉ relativeCoboundaries (ZMod 2) S (ZMod 2) {p}ᶜ (n + 1))
    {b : singularChain F (n + 1)} (hb : IsModTwoCycle (univᶜ : Set F) b)
    (hb' : ∀ x : F, modTwoClass ({x}ᶜ : Set F) (n + 1) b ≠ 0) (g : C(F, S))
    (hg : ∀ x, g x = p → ∃ W : Set F, IsOpen W ∧ x ∈ W ∧ IsOpenEmbedding fun y : W => g y) :
    Finsupp.linearCombination ℤ θ (singularChainPush (n + 1) g b) =
      ((g ⁻¹' {p}).ncard : ZMod 2) := by
  classical
  have := hF.2.1
  have := hS.2.1
  let K : Set F := g ⁻¹' {p}
  have hKc : IsCompact K := (isClosed_singleton.preimage g.continuous).isCompact
  choose W hW hxW hWe using fun x : K => hg x x.2
  have hinj : ∀ (x : K) (y : F), y ∈ W x → y ∈ K → y = x := fun x y hy hyK =>
    congrArg Subtype.val (@(hWe x).injective ⟨y, hy⟩ ⟨x, hxW x⟩ (Eq.trans hyK x.2.symm))
  have hKf : K.Finite := by
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover W hW fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxW _⟩
    refine (t.finite_toSet.image Subtype.val).subset fun y hy => ?_
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨x, hxt, (hinj x y hyx hy).symm⟩
  have := hKf.fintype
  let ι : ∀ x : K, C(W x, F) := fun x => ⟨Subtype.val, continuous_subtype_val⟩
  have hι : ∀ x, IsOpenEmbedding (ι x) := fun x => (hW x).isOpenEmbedding_subtypeVal
  let v : ∀ x : K, W x := fun x => ⟨x, hxW x⟩
  -- small chains at the points over `p`
  have hd : ∀ x : K, ∃ d : singularChain (W x) (n + 1), IsModTwoCycle ({v x}ᶜ : Set (W x)) d ∧
      modTwoClass ({v x}ᶜ : Set (W x)) (n + 1) d ≠ 0 := fun x => by
    have hm : MapsTo (ι x) ({v x}ᶜ : Set (W x)) ({(x : F)}ᶜ : Set F) :=
      fun w hw h => hw (Subtype.ext h)
    obtain ⟨w, hw⟩ := (homologyAlong.bijective_map_singleton_of_isOpenEmbedding (ZMod 2) (ι x)
      (hι x) (v x) isClosed_singleton hm (n + 1)).2 (modTwoClass ({(x : F)}ᶜ : Set F) (n + 1) b)
    obtain ⟨d, hd, rfl⟩ := exists_modTwoClass_eq w
    exact ⟨d, hd, fun h => hb' x (hw.symm.trans (by rw [h, map_zero]))⟩
  choose d hd hd' using hd
  let c : singularChain F (n + 1) := ∑ x, singularChainPush (n + 1) (ι x) (d x)
  have hcx : ∀ x, IsModTwoCycle Kᶜ (singularChainPush (n + 1) (ι x) (d x)) := fun x =>
    (hd x).push (ι x) fun w hw hwK => hw (Subtype.ext (hinj x w w.2 hwK))
  have hc : IsModTwoCycle Kᶜ c := .sum _ hcx
  have hc' : ∀ x ∈ K, modTwoClass ({x}ᶜ : Set F) (n + 1) c ≠ 0 := fun x hx => by
    have hs : Kᶜ ⊆ ({x}ᶜ : Set F) := compl_subset_compl.2 (singleton_subset_iff.2 hx)
    rw [modTwoClass_sum_eq (⟨x, hx⟩ : K) ((hcx _).mono hs) fun y hy => ?_]
    · exact modTwoClass_push_ne_zero (ι ⟨x, hx⟩) (hι _) (v ⟨x, hx⟩) (hd _) (hd' _)
    · refine singularChainPush_mem_singularChainsIn_of_forall (n + 1) (ι y) (T := {x}ᶜ)
        (fun w hw => hy (Subtype.ext ?_)) _
      have hwx : (w : F) = x := hw
      exact (hinj y x (hwx ▸ w.2) hx).symm
  -- compare the two chains
  have hgθ := (relativeCocycleMap (ZMod 2) (ZMod 2) (n + 1) g
    (show MapsTo g Kᶜ ({p}ᶜ : Set S) from fun x hx => hx) ⟨θ, hθ⟩).2
  have key := linearCombination_eq_of_forall_modTwoClass_ne_zero hF hKc (fun x _ => hFb x) hgθ
    (hb.mono (compl_subset_compl.2 (subset_univ K))) hc (fun x _ => hb' x) hc'
  rw [linearCombination_singularChainPush]
  refine key.trans ?_
  change Finsupp.linearCombination ℤ (θ ∘ singularSimplexMap (n + 1) g) c = _
  rw [map_sum, ncard_eq_toFinset_card' K]
  have h1 : ∀ x : K, Finsupp.linearCombination ℤ (θ ∘ singularSimplexMap (n + 1) g)
      (singularChainPush (n + 1) (ι x) (d x)) = 1 := fun x => by
    rw [← linearCombination_singularChainPush, ← singularChainPush_comp]
    have hgx : (g.comp (ι x)) (v x) = p := x.2
    have h2 := modTwoClass_push_ne_zero (g.comp (ι x)) (hWe x) (v x) (hd x) (hd' x)
    have h3 := (hd x).push (g.comp (ι x)) (T := ({p}ᶜ : Set S)) fun w hw h =>
      hw ((hWe x).injective (Eq.trans h hgx.symm))
    rw [hgx] at h2
    exact linearCombination_eq_one_of_modTwoClass_ne_zero hS hp hθ hn h3 h2
  rw [Finset.sum_congr rfl fun x _ => h1 x]
  simp [K]

end TopManifold
