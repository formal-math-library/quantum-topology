import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension

/-!
# Extensions over linear zeros are bijective

If the map given on the invariant open set has an inverse commuting with the flows, so has its
extension over the orbits of boxes about linear zeros.

## Main results

* `exists_linear_extension_inverse`.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n i : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [T2Space N] {X : M → EuclideanSpace ℝ (Fin n)}
  {Y : N → EuclideanSpace ℝ (Fin n)} {fM : ℝ → M → M} {fN : ℝ → N → N} {ι : Type*}
  {c : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {c' : ι → OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))}
  {p : ι → M} {q : ι → N} {r r' : ι → ℝ}

/-- The points of the invariant set together with the orbits meeting the boxes. -/
def extensionDomain (fM : ℝ → M → M) (W : Set M)
    (c : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (U : ι → Set (EuclideanSpace ℝ (Fin n))) : Set M :=
  W ∪ ⋃ a, {x | ∃ t, fM t x ∈ (c a).source ∩ c a ⁻¹' U a}

/-- An invertible map commuting with the flows between invariant open sets extends to an
invertible one over the orbits of boxes about linear zeros, where it is prescribed by linear maps
commuting with the rates. -/
theorem exists_linear_extension_inverse (hM : IsFlowOf fM X) (hN : IsFlowOf fN Y)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hY : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) N))
    (hc : ∀ a, IsLinearChart X (p a) i (c a)) (hc' : ∀ a, IsLinearChart Y (q a) i (c' a))
    (hr : ∀ a, 0 < r a) (hr' : ∀ a, 0 < r' a) (hr₁ : ∀ a, coordBox (r a) ⊆ (c a).target)
    (hr₂ : ∀ a, coordBox (r' a) ⊆ (c' a).target) (hp : Function.Injective p)
    (hq : Function.Injective q)
    {L : ι → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hL : ∀ a y, L a (rateMap i y) = rateMap i (L a y))
    {U : ι → Set (EuclideanSpace ℝ (Fin n))} (hU : ∀ a, IsOpen (U a))
    (hU₁ : ∀ a, U a ⊆ coordBox (r a)) (hU₂ : ∀ a, ∀ y ∈ U a, L a y ∈ coordBox (r' a))
    {W : Set M} {W' : Set N} {g : M → N} {g' : N → M} (hW : IsOpen W) (hW' : IsOpen W')
    (hinv : ∀ x t, x ∈ W → fM t x ∈ W) (hinv' : ∀ x t, x ∈ W' → fN t x ∈ W')
    (hgW : MapsTo g W W') (hgW' : MapsTo g' W' W) (hleft : LeftInvOn g' g W)
    (hright : LeftInvOn g g' W') (hg : ∀ x t, x ∈ W → g (fM t x) = fN t (g x))
    (hgd : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g x)
    (hgd' : ∀ x ∈ W', IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ g' x) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hout : ∀ a, ∀ y ∈ U a, (c a).symm y ∉ W ↔ ∀ l, morseSign i l = d → y l = 0)
    (hout' : ∀ a, ∀ y ∈ U a, (c' a).symm (L a y) ∉ W' ↔ ∀ l, morseSign i l = d → L a y l = 0)
    (hgl : ∀ a, ∀ y ∈ U a, (c a).symm y ∈ W → g ((c a).symm y) = (c' a).symm (L a y)) :
    ∃ (h : M → N) (h' : N → M), EqOn h g W ∧ EqOn h' g' W' ∧
      (∀ a, ∀ y ∈ U a, h ((c a).symm y) = (c' a).symm (L a y)) ∧
      MapsTo h (extensionDomain fM W c U) (extensionDomain fN W' c' fun a => L a '' U a) ∧
      MapsTo h' (extensionDomain fN W' c' fun a => L a '' U a) (extensionDomain fM W c U) ∧
      LeftInvOn h' h (extensionDomain fM W c U) ∧
      LeftInvOn h h' (extensionDomain fN W' c' fun a => L a '' U a) ∧
      (∀ x ∈ extensionDomain fM W c U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ h x ∧
        ∀ t, h (fM t x) = fN t (h x)) ∧
      ∀ x ∈ extensionDomain fN W' c' (fun a => L a '' U a),
        IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ h' x ∧ ∀ t, h' (fN t x) = fM t (h' x) := by
  have hg' : ∀ x t, x ∈ W' → g' (fN t x) = fM t (g' x) := fun x t hx => by
    conv_lhs => rw [← hright hx, ← hg _ t (hgW' hx), hleft (hinv _ t (hgW' hx))]
  have hU' : ∀ a, IsOpen (L a '' U a) := fun a => (L a).toHomeomorph.isOpenMap _ (hU a)
  have hLs : ∀ a y, (L a).symm (rateMap i y) = rateMap i ((L a).symm y) := fun a y =>
    (L a).injective (by simp [hL])
  have hmem : ∀ a, ∀ y ∈ U a, (c' a).symm (L a y) ∈ W' → (c a).symm y ∈ W := fun a y hy hw => by
    by_contra hne
    exact (hout' a y hy).2 (forall_map_eq_zero_of_commutes (hL a) hd ((hout a y hy).1 hne)) hw
  obtain ⟨h, h₁, h₂, h₃⟩ := exists_linear_extension hM hN hX hY hc hc' hr hr₁ hr₂ hp hL hU hU₁
    hU₂ hW hinv hg hgd hd (fun a y hy => (hout a y hy).1) hgl
  obtain ⟨k, k₁, k₂, k₃⟩ := exists_linear_extension (L := fun a => (L a).symm)
    (U := fun a => L a '' U a) hN hM hY hX hc' hc hr' hr₂ hr₁ hq hLs hU'
    (fun a => image_subset_iff.2 (hU₂ a))
    (fun a => by rintro _ ⟨y, hy, rfl⟩; simpa using hU₁ a hy) hW' hinv' hg' hgd' hd
    (fun a => by rintro _ ⟨y, hy, rfl⟩; exact (hout' a y hy).1)
    (fun a => by
      rintro _ ⟨y, hy, rfl⟩ hw
      have hy' := hmem a y hy hw
      rw [← hgl a y hy hy', hleft hy', ContinuousLinearEquiv.symm_apply_apply])
  -- A point of either domain is in the invariant set or flows to the image of a box point.
  have hb : ∀ a x t, fM t x ∈ (c a).source ∩ c a ⁻¹' U a → ∃ y ∈ U a, fM t x = (c a).symm y :=
    fun a x t hx => ⟨_, hx.2, ((c a).left_inv hx.1).symm⟩
  have hb' : ∀ a x t, fN t x ∈ (c' a).source ∩ c' a ⁻¹' (L a '' U a) →
      ∃ y ∈ U a, fN t x = (c' a).symm (L a y) := fun a x t ⟨hs, y, hy, e⟩ =>
    ⟨y, hy, by rw [e, (c' a).left_inv hs]⟩
  refine ⟨h, k, h₁, k₁, h₂, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, h₃,
    k₃⟩
  · rcases hx with hx | hx
    · exact .inl (h₁ hx ▸ hgW hx)
    · obtain ⟨a, t, ht⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy, e⟩ := hb a x t ht
      refine .inr (mem_iUnion.2 ⟨a, t, ?_⟩)
      rw [← (h₃ x (.inr hx)).2 t, e, h₂ a y hy]
      refine ⟨(c' a).map_target (hr₂ a (hU₂ a y hy)), ?_⟩
      rw [mem_preimage, (c' a).right_inv (hr₂ a (hU₂ a y hy))]
      exact mem_image_of_mem _ hy
  · rcases hx with hx | hx
    · exact .inl (k₁ hx ▸ hgW' hx)
    · obtain ⟨a, t, ht⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy, e⟩ := hb' a x t ht
      refine .inr (mem_iUnion.2 ⟨a, t, ?_⟩)
      rw [← (k₃ x (.inr hx)).2 t, e, k₂ a _ (mem_image_of_mem _ hy),
        ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨(c a).map_target (hr₁ a (hU₁ a hy)), ?_⟩
      rw [mem_preimage, (c a).right_inv (hr₁ a (hU₁ a hy))]
      exact hy
  · rcases hx with hx | hx
    · rw [h₁ hx, k₁ (hgW hx), hleft hx]
    · obtain ⟨a, t, ht⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy, e⟩ := hb a x t ht
      rw [← hM.neg_apply t x, e]
      have hz : (c a).symm y ∈ W ∪ ⋃ b, {z | ∃ s, fM s z ∈ (c b).source ∩ c b ⁻¹' U b} :=
        .inr (mem_iUnion.2 ⟨a, 0, by rw [hM.map_zero, ← e]; exact ht⟩)
      have hw : (c' a).symm (L a y) ∈
          W' ∪ ⋃ b, {z | ∃ s, fN s z ∈ (c' b).source ∩ c' b ⁻¹' (L b '' U b)} := by
        have hy₂ := hr₂ a (hU₂ a y hy)
        refine .inr (mem_iUnion.2 ⟨a, 0, ?_⟩)
        rw [hN.map_zero, mem_inter_iff, mem_preimage, (c' a).right_inv hy₂]
        exact ⟨(c' a).map_target hy₂, mem_image_of_mem _ hy⟩
      rw [(h₃ _ hz).2, h₂ a y hy, (k₃ _ hw).2, k₂ a _ (mem_image_of_mem _ hy),
        ContinuousLinearEquiv.symm_apply_apply]
  · rcases hx with hx | hx
    · rw [k₁ hx, h₁ (hgW' hx), hright hx]
    · obtain ⟨a, t, ht⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy, e⟩ := hb' a x t ht
      rw [← hN.neg_apply t x, e]
      have hz : (c' a).symm (L a y) ∈
          W' ∪ ⋃ b, {z | ∃ s, fN s z ∈ (c' b).source ∩ c' b ⁻¹' (L b '' U b)} :=
        .inr (mem_iUnion.2 ⟨a, 0, by rw [hN.map_zero, ← e]; exact ht⟩)
      have hw : (c a).symm y ∈ W ∪ ⋃ b, {z | ∃ s, fM s z ∈ (c b).source ∩ c b ⁻¹' U b} := by
        have hy₁ := hr₁ a (hU₁ a hy)
        refine .inr (mem_iUnion.2 ⟨a, 0, ?_⟩)
        rw [hM.map_zero, mem_inter_iff, mem_preimage, (c a).right_inv hy₁]
        exact ⟨(c a).map_target hy₁, hy⟩
      rw [(k₃ _ hz).2, k₂ a _ (mem_image_of_mem _ hy), ContinuousLinearEquiv.symm_apply_apply,
        (h₃ _ hw).2, h₂ a y hy]

end Canon
