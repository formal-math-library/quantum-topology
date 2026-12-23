/-
A fundamental cycle of a 3-manifold split along tori.
-/
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Orientation
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Homotopy
import Canon.Manifold3.GromovNorm.Proofs.Tori.Pieces

/-!
# A fundamental cycle cut along tori

Let `c : S × ℝ → M` be the product neighbourhood along which `M` is cut.  A map homotopic to the
identity away from the band squeezes `|t| ≤ 1 / 2` onto the closed slab and pushes the rest of
the band out of the open slab.  The image of a subdivided fundamental chain is then the sum of a
chain in each piece and a chain in the slab and the boundary of the manifold, and the chain in a
piece is fundamental for the orientation restricted to it.

## Main results

* `Manifold3.Additivity.exists_slab_collapse`: the map.
* `Manifold3.Additivity.exists_cut_chain`: the split chain.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold SingularSubdivision Finsupp
open Manifold3.GromovThurston
open scoped unitInterval

noncomputable section

universe u

namespace Manifold3.Additivity

variable {M : Type u} [TopologicalSpace M]

/-- The new height of a point of height `t`: the middle half goes onto `[-1, 1]`, the points of
height `1 / 2 ≤ |t| ≤ 2` to `±1`, and the points of height `3 ≤ |t|` stay. -/
def slabHeight (t : ℝ) : ℝ :=
  max (-1) (min 1 (2 * t)) + max 0 (min (2 * (t - 2)) (t - 1)) -
    max 0 (min (2 * (-t - 2)) (-t - 1))

theorem slabHeight_of_three_le {t : ℝ} (ht : 3 ≤ |t|) : slabHeight t = t := by
  simp only [slabHeight, max_def, min_def]
  rcases le_abs.1 ht with h | h <;> split_ifs <;> linarith

theorem abs_slabHeight_le {t : ℝ} (ht : |t| ≤ 2) : slabHeight t ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 ht
  simp only [slabHeight, max_def, min_def, mem_Icc]
  constructor <;> split_ifs <;> linarith

theorem one_le_abs_slabHeight {t : ℝ} (ht : 1 / 2 < |t|) : 1 ≤ |slabHeight t| := by
  simp only [slabHeight, max_def, min_def]
  rcases lt_abs.1 ht with h | h
  · refine le_abs.2 (Or.inl ?_)
    split_ifs <;> linarith
  · refine le_abs.2 (Or.inr ?_)
    split_ifs <;> linarith

variable {S : Set M} {c : S × ℝ → M}

/-- **The collapse of a band onto its slab.** -/
theorem exists_slab_collapse [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c) :
    ∃ H : C(M × I, M), (∀ x, H (x, 0) = x) ∧ (∀ x ∉ range c, ∀ s, H (x, s) = x) ∧
      (∀ x, x ∉ c '' {p | |p.2| ≤ 1 / 2} → H (x, 1) ∉ c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}) ∧
      ∀ x ∈ c '' {p | |p.2| < 2}, H (x, 1) ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  classical
  rcases isEmpty_or_nonempty S with hSe | hSne
  · refine ⟨ContinuousMap.fst, fun _ => rfl, fun _ _ _ => rfl, fun x _ => ?_, ?_⟩
    · rintro ⟨⟨q, -⟩, -⟩
      exact hSe.false q
    · rintro x ⟨⟨q, -⟩, -⟩
      exact hSe.elim q
  let G : M × I → M := fun p => if h : p.1 ∈ range c then
      c (h.choose.1, (1 - (p.2 : ℝ)) * h.choose.2 + p.2 * slabHeight h.choose.2) else p.1
  have hG : ∀ (q : S × ℝ) (s : I),
      G (c q, s) = c (q.1, (1 - (s : ℝ)) * q.2 + s * slabHeight q.2) := fun q s => by
    have h : c q ∈ range c := mem_range_self q
    show dite (c q ∈ range c) _ _ = _
    rw [dif_pos h, hc.injective h.choose_spec]
  have hGid : ∀ x, x ∉ range c → ∀ s, G (x, s) = x := fun x hx s => dif_neg hx
  have hK : IsClosed (c '' {p : S × ℝ | |p.2| ≤ 3}) := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    refine (IsCompact.image ?_ hc.continuous).isClosed
    have : {p : S × ℝ | |p.2| ≤ 3} = univ ×ˢ Icc (-3 : ℝ) 3 := by
      ext p
      simp [abs_le]
    rw [this]
    exact isCompact_univ.prod isCompact_Icc
  have hslab : Continuous slabHeight := by
    unfold slabHeight
    fun_prop
  have hcont : Continuous G := by
    refine continuous_iff_continuousAt.2 fun ⟨x, s⟩ => ?_
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      refine ((hc.prodMap (IsOpenEmbedding.id (X := I))).continuousAt_iff (x := (q, s))).1
        (Continuous.continuousAt ?_)
      have he : G ∘ Prod.map c id = fun p : (S × ℝ) × I =>
          c (p.1.1, (1 - (p.2 : ℝ)) * p.1.2 + p.2 * slabHeight p.1.2) := funext fun p => hG p.1 p.2
      rw [he]
      exact hc.continuous.comp (by fun_prop)
    · refine continuousAt_fst.congr ?_
      filter_upwards [continuousAt_fst (hK.isOpen_compl.mem_nhds
        (show x ∈ (c '' _)ᶜ from fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩))] with p hp
      by_cases hp' : p.1 ∈ range c
      · obtain ⟨q, hq⟩ := hp'
        obtain ⟨y, s'⟩ := p
        subst hq
        have h3 : 3 ≤ |q.2| := le_of_lt (lt_of_not_ge fun h => hp ⟨q, h, rfl⟩)
        rw [hG, slabHeight_of_three_le h3]
        show c q = c (q.1, _)
        refine congrArg c (Prod.ext rfl ?_)
        show q.2 = (1 - (s' : ℝ)) * q.2 + s' * q.2
        ring
      · exact (hGid p.1 hp' p.2).symm
  refine ⟨⟨G, hcont⟩, fun x => ?_, hGid, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      show G (c q, 0) = c q
      simp [hG]
    · exact hGid x h 0
  · by_cases h : x ∈ range c
    · obtain ⟨q, rfl⟩ := h
      show G (c q, 1) ∉ _
      rw [hG]
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul,
        hc.injective.mem_set_image, mem_ofPred_eq, mem_Ioo, ← abs_lt, not_lt]
      exact one_le_abs_slabHeight (lt_of_not_ge fun h => hx ⟨q, h, rfl⟩)
    · show G (x, 1) ∉ _
      rw [hGid x h]
      exact fun ⟨q, _, hq⟩ => h ⟨q, hq⟩
  · obtain ⟨q, hq, rfl⟩ := hx
    exact ⟨_, by simpa using abs_slabHeight_le (le_of_lt hq), (hG q 1).symm⟩

/-- A torus band does not meet the boundary. -/
theorem notMem_boundary_band {k : ℕ} (eS : S ≃ₜ Fin k × (Circle × Circle))
    (hc : IsOpenEmbedding c) (p : S × ℝ) : c p ∉ manifoldBoundary (2 + 1) M := fun h => by
  obtain ⟨Θ, hΘ⟩ := exists_chart_prod (k := 2) (m := 1) (y := p.1) (x := p.2)
    (exists_chart_of_homeomorph_tori eS p.1)
    ⟨((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
      ).symm.toHomeomorph.toOpenPartialHomeomorph, mem_univ _⟩
  exact notMem_boundary_of_mem_source Θ hΘ ((mem_boundary_iff_of_isOpenEmbedding hc p).1 h)

/-- **A chain split along a band.**  A chain with boundary in a set `Y` off the band differs by
a boundary and a chain of simplices each in the slab or in `Y` from a sum of chains in the
components of what is left, each of which has its boundary in the union of `Y` and the slab. -/
theorem exists_chain_split [T2Space M] (hS : IsCompact S) (hc : IsOpenEmbedding c) {N : Set M}
    (hNdef : N = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {Y : Set M} (hband : ∀ p, c p ∉ Y)
    [Fintype {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x}] (z : SChain M (2 + 1))
    (hz : ∀ τ ∈ (sbdry M 2 z).support, range τ ⊆ Y) :
    ∃ (w : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
        SChain ↥(P : Set M) (2 + 1)) (v : SChain M (2 + 1)) (b : SChain M (2 + 2)),
      z = (∑ P, push ⟨Subtype.val, continuous_subtype_val⟩ (2 + 1) (w P)) + v +
        sbdry M (2 + 1) b ∧
      (∀ τ ∈ v.support, range τ ⊆ Y ∨ range τ ⊆ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∧
      ∀ P, ∀ τ ∈ (sbdry _ 2 (w P)).support, ∀ t,
        (τ t : M) ∈ Y ∨ (τ t : M) ∈ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  set slab := c '' {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} with hslab
  obtain ⟨H, hH0, hHid, hH₁, hH₂⟩ := exists_slab_collapse hS hc
  let R : C(M, M) := H.comp ⟨fun x => (x, 1), by fun_prop⟩
  have hYc : ∀ x ∈ Y, x ∉ range c := fun x hx ⟨p, hp⟩ => hband p (hp ▸ hx)
  have hRY : MapsTo R Y Y := fun x hx => by
    show H (x, 1) ∈ Y
    rwa [hHid x (hYc x hx)]
  have hidY : MapsTo (ContinuousMap.id M) Y Y := mapsTo_id Y
  -- the collapse keeps the class
  have hRz : ∀ τ ∈ (sbdry M 2 (push R (2 + 1) z)).support, range τ ⊆ Y := by
    intro τ hτ
    rw [← push_sbdry] at hτ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro _ ⟨t, rfl⟩
    exact hRY (hz ρ hρ ⟨t, rfl⟩)
  have hsubz : ∀ τ ∈ (sbdry M 2 (z - push R (2 + 1) z)).support, range τ ⊆ Y := fun τ hτ => by
    rw [map_sub] at hτ
    exact (Finset.mem_union.1 (Finsupp.support_sub hτ)).elim (hz τ) (hRz τ)
  obtain ⟨b₁, e₁, hbe, he₁⟩ := (relativeClass_eq_zero_iff _ hsubz).1 (by
    rw [relativeClass_sub z _ hz hRz, sub_eq_zero, ← map_relativeClass R hRY z hz,
      ← map_eq_of_pairHomotopy ℤ hidY hRY H (fun x => hH0 x) (fun _ => rfl)
        (fun x hx s => by rw [hHid x (hYc x hx)]; exact hx) (2 + 1),
      map_id_relativeClass hidY z hz])
  -- subdivision
  let U₁ : Set M := (c '' {p | |p.2| ≤ 1 / 2})ᶜ
  let U₂ : Set M := c '' {p | |p.2| < 2}
  have hU : ⋃ U ∈ ({U₁, U₂} : Set (Set M)), interior U = univ := by
    have h1 : IsOpen U₁ := by
      refine (IsCompact.image ?_ hc.continuous).isClosed.isOpen_compl
      have : {p : S × ℝ | |p.2| ≤ 1 / 2} = univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
        ext p
        simp [abs_le]
      rw [this]
      exact isCompact_univ.prod isCompact_Icc
    have h2 : IsOpen U₂ := hc.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ U₁
    · exact mem_iUnion₂.2 ⟨U₁, Or.inl rfl, h1.interior_eq.symm ▸ hx⟩
    · obtain ⟨p, hp, rfl⟩ := not_not.1 hx
      exact mem_iUnion₂.2 ⟨U₂, Or.inr rfl, h2.interior_eq.symm ▸
        ⟨p, lt_of_le_of_lt hp (show (1 / 2 : ℝ) < 2 by norm_num), rfl⟩⟩
  set z' := z - sbdry M (2 + 1) (hop {U₁, U₂} (2 + 1) z) - hop {U₁, U₂} 2 (sbdry M 2 z) with hz'
  have hsmall : SmallSupp {U₁, U₂} z' := smallSupp_sub_hop hU z
  have hbdrySmall : ∀ {A : Set M} {m : ℕ} {d : SChain M (m + 1)}, SmallSupp ({A} : Set (Set M)) d →
      SmallSupp ({A} : Set (Set M)) (sbdry M m d) := fun {A m d} hd =>
    hd.apply _ fun ρ hρ => by
      rw [sbdry_single]
      exact smallSupp_sum _ _ fun i _ => (smallSupp_single (hρ.comp (face m i)) 1).zsmul _
  have hmem : ∀ {A : Set M} {m : ℕ} {d : SChain M m}, SmallSupp ({A} : Set (Set M)) d →
      ∀ τ ∈ d.support, range τ ⊆ A := fun {A m d} hd τ hτ => by
    obtain ⟨_, rfl, h⟩ := hd τ hτ
    exact h
  have hhop : SmallSupp ({Y} : Set (Set M)) (hop {U₁, U₂} 2 (sbdry M 2 z)) :=
    SmallSupp.map_hop fun τ hτ => ⟨Y, rfl, hz τ hτ⟩
  have hz'Y : SmallSupp ({Y} : Set (Set M)) (sbdry M 2 z') := by
    rw [hz', map_sub, map_sub, sbdry_sbdry, sub_zero]
    exact SmallSupp.sub (fun τ hτ => ⟨Y, rfl, hz τ hτ⟩) (hbdrySmall hhop)
  -- the part off the middle and the part in the band
  let z₁ := z'.filter fun ρ : C(Splx (2 + 1), M) => range ρ ⊆ U₁
  let z₂ := z'.filter fun ρ : C(Splx (2 + 1), M) => ¬ range ρ ⊆ U₁
  have hz₁₂ : z₁ + z₂ = z' := Finsupp.filter_add_filter_not _ _
  have hy₁ : ∀ τ ∈ (push R (2 + 1) z₁).support, range τ ⊆ N := by
    intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rw [Finsupp.support_filter, Finset.mem_filter] at hρ
    rintro _ ⟨t, rfl⟩
    exact hNdef ▸ hH₁ _ (hρ.2 ⟨t, rfl⟩)
  have hy₂ : ∀ τ ∈ (push R (2 + 1) z₂).support, range τ ⊆ slab := by
    intro τ hτ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rw [Finsupp.support_filter, Finset.mem_filter] at hρ
    obtain ⟨V, hV, hρV⟩ := hsmall ρ hρ.1
    rcases hV with rfl | rfl
    · exact absurd hρV hρ.2
    · rintro _ ⟨t, rfl⟩
      exact hH₂ _ (hρV ⟨t, rfl⟩)
  let y : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} → SChain M (2 + 1) := fun P =>
    (push R (2 + 1) z₁).filter fun τ : C(Splx (2 + 1), M) => range τ ⊆ P
  have hyP : ∀ P, ∀ τ ∈ (y P).support, range τ ⊆ P := fun P τ hτ => by
    rw [Finsupp.support_filter, Finset.mem_filter] at hτ
    exact hτ.2
  have hdisj : ∀ P Q : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ((P : Set M) ∩ Q).Nonempty → P = Q := by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ ⟨x, hxa, hxb⟩
    exact Subtype.ext ((connectedComponentIn_eq hxa).trans (connectedComponentIn_eq hxb).symm)
  have hysum : ∑ P, y P = push R (2 + 1) z₁ := by
    ext τ
    rw [Finsupp.finsetSum_apply]
    by_cases hτ : τ ∈ (push R (2 + 1) z₁).support
    · have hN' := hy₁ τ hτ
      obtain ⟨x, hx⟩ : (range τ).Nonempty := ⟨_, ⟨stdSimplex.vertex 0, rfl⟩⟩
      have hconn : IsPreconnected (range τ) := by
        have : PreconnectedSpace (Splx (2 + 1)) := by
          exact Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (2 + 1 + 1))).isPreconnected
        exact isPreconnected_range τ.continuous
      let P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} :=
        ⟨connectedComponentIn N x, x, hN' hx, rfl⟩
      have hP : range τ ⊆ P := hconn.subset_connectedComponentIn hx hN'
      rw [Finset.sum_eq_single P (fun Q _ hQ => Finsupp.filter_apply_neg _ _ fun h =>
        hQ (hdisj Q P ⟨x, h hx, hP hx⟩)) (by simp)]
      exact Finsupp.filter_apply_pos _ _ hP
    · rw [Finsupp.notMem_support_iff] at hτ
      simp [y, Finsupp.filter_apply, hτ]
  choose w hw using fun P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} => SmallBoundary.exists_push_subtype_eq (P : Set M) (y P) (hyP P)
  let v := push R (2 + 1) z₂ + push R (2 + 1) (hop {U₁, U₂} 2 (sbdry M 2 z)) + e₁
  have hv : ∀ τ ∈ v.support, range τ ⊆ Y ∨ range τ ⊆ slab := by
    intro τ hτ
    rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · exact Or.inr (hy₂ τ h)
      · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
        refine Or.inl ?_
        rintro _ ⟨t, rfl⟩
        exact hRY (hmem hhop ρ hρ ⟨t, rfl⟩)
    · exact Or.inl (he₁ τ h)
  let b := push R (2 + 2) (hop {U₁, U₂} (2 + 1) z) + b₁
  have heq : z = (∑ P, push ⟨Subtype.val, continuous_subtype_val⟩ (2 + 1) (w P)) + v +
      sbdry M (2 + 1) b := by
    simp only [hw, v, b, map_add, ← push_sbdry]
    rw [hysum]
    have h1 : z = push R (2 + 1) z + (sbdry M (2 + 1) b₁ + e₁) := by rw [← hbe]; abel
    have h2 : push R (2 + 1) z = push R (2 + 1) z₁ + push R (2 + 1) z₂ +
        push R (2 + 1) (sbdry M (2 + 1) (hop {U₁, U₂} (2 + 1) z)) +
        push R (2 + 1) (hop {U₁, U₂} 2 (sbdry M 2 z)) := by
      rw [← map_add, ← map_add, ← map_add, hz₁₂, hz']
      congr 1
      abel
    rw [h2] at h1
    refine h1.trans ?_
    abel
  refine ⟨w, v, b, heq, hv, fun P => ?_⟩
  intro τ hτ
  let τ' : C(Splx 2, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(P : Set M), M)).comp τ
  have hinj : Function.Injective fun ρ : C(Splx 2, ↥(P : Set M)) =>
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(P : Set M), M)).comp ρ := fun ρ ρ' h =>
    ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun h t)
  have hτ' : τ' ∈ (sbdry M 2 (y P)).support := by
    rw [← hw P, ← push_sbdry]
    rw [push, lmapDomain_apply, Finsupp.mapDomain_support_of_injective hinj]
    exact Finset.mem_image_of_mem _ hτ
  have htot : sbdry M 2 (y P) = sbdry M 2 (push R (2 + 1) z') -
      sbdry M 2 (push R (2 + 1) z₂) -
      ∑ Q ∈ Finset.univ.erase P, sbdry M 2 (y Q) := by
    rw [← map_sum (sbdry M 2), ← map_sub (sbdry M 2), ← map_sub (sbdry M 2), ← hz₁₂, map_add,
      add_sub_cancel_right, ← hysum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ P), add_sub_cancel_right]
  rw [htot] at hτ'
  intro t
  have hmemP : (τ t : M) ∈ (P : Set M) := (τ t).2
  rcases Finset.mem_union.1 (Finsupp.support_sub hτ') with h | h
  · rcases Finset.mem_union.1 (Finsupp.support_sub h) with h | h
    · rw [← push_sbdry] at h
      obtain ⟨ρ, hρ, he⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
      have : (τ t : M) ∈ Y := by
        rw [show (τ t : M) = R (ρ t) from (DFunLike.congr_fun he t).symm]
        exact hRY (hmem hz'Y ρ hρ ⟨t, rfl⟩)
      exact Or.inl this
    · exact Or.inr (hmem (hbdrySmall fun τ hτ => ⟨slab, rfl, hy₂ τ hτ⟩) τ' h ⟨t, rfl⟩)
  · obtain ⟨Q, hQ, hQ'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    have := hmem (hbdrySmall fun τ hτ => ⟨(Q : Set M), rfl, hyP Q τ hτ⟩) τ' hQ' ⟨t, rfl⟩
    exact absurd (hdisj Q P ⟨_, this, hmemP⟩) (Finset.mem_erase.1 hQ).1

variable [T2Space M] [CompactSpace M] (hM : IsTopologicalManifold (2 + 1) M)
include hM

/-- An interior point of a piece is an interior point of the manifold and has the piece as a
neighbourhood. -/
theorem piece_interior (hbd : HasToroidalBoundary M) {N : Set M} {k : ℕ}
    (eS : S ≃ₜ Fin k × (Circle × Circle)) (hN : IsCutAlong S N) {x₀ : M} (hx₀ : x₀ ∈ N)
    (x : ↥(connectedComponentIn N x₀))
    (hx : x ∉ manifoldBoundary (2 + 1) ↥(connectedComponentIn N x₀)) :
    connectedComponentIn N x₀ ∈ 𝓝 (x : M) ∧ (x : M) ∉ manifoldBoundary (2 + 1) M := by
  obtain ⟨hNc, hNm, -, U, hU, hUN, hint⟩ := cut_isManifold hM hbd eS hN
  have : CompactSpace ↥N := isCompact_iff_compactSpace.1 hNc.isCompact
  have := hNm.locallyPathConnectedSpace
  have hι : IsOpenEmbedding (Set.inclusion (connectedComponentIn_subset N x₀)) :=
    ⟨IsEmbedding.inclusion _, by
      rw [range_inclusion]
      convert isOpen_connectedComponent (x := (⟨x₀, hx₀⟩ : ↥N)) using 1
      ext y
      rw [mem_ofPred_eq, connectedComponentIn_eq_image hx₀,
        Subtype.val_injective.mem_set_image]⟩
  obtain ⟨h₁, h₂⟩ := hint (Set.inclusion (connectedComponentIn_subset N x₀) x)
    fun h => hx ((mem_boundary_iff_of_isOpenEmbedding hι x).1 h)
  obtain ⟨O, hO, hOP⟩ := isOpen_induced_iff.1 hι.isOpen_range
  refine ⟨Filter.mem_of_superset ((hU.inter hO).mem_nhds
    ⟨h₁, (Set.ext_iff.1 hOP (Set.inclusion _ x)).2 ⟨x, rfl⟩⟩) ?_, h₂⟩
  rintro y ⟨hyU, hyO⟩
  obtain ⟨w, hw⟩ := (Set.ext_iff.1 hOP ⟨y, hUN hyU⟩).1 hyO
  have hwy : (w : M) = y := congrArg Subtype.val hw
  rw [← hwy]
  exact w.2

omit hM in
/-- **The chain in a piece is fundamental** for an orientation of the piece, if the rest of the
chain misses the interior of the piece. -/
theorem exists_rOrientation_piece {P : Set M}
    (hM : IsTopologicalManifold (2 + 1) M) (hPm : IsTopologicalManifold (2 + 1) ↥P)
    (hint : ∀ x : ↥P, x ∉ manifoldBoundary (2 + 1) ↥P →
      P ∈ 𝓝 (x : M) ∧ (x : M) ∉ manifoldBoundary (2 + 1) M)
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) (z : SChain M (2 + 1))
    (hz : ∀ τ ∈ (sbdry M 2 z).support, range τ ⊆ manifoldBoundary (2 + 1) M)
    (hμ : IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (2 + 1) M) z))
    (wP : SChain ↥P (2 + 1))
    (hwb : ∀ τ ∈ (sbdry ↥P 2 wP).support, range τ ⊆ manifoldBoundary (2 + 1) ↥P)
    (r : SChain M (2 + 1)) (b : SChain M (2 + 2))
    (heq : z = push ⟨Subtype.val, continuous_subtype_val⟩ (2 + 1) wP + r + sbdry M (2 + 1) b)
    (hr : ∀ x : ↥P, x ∉ manifoldBoundary (2 + 1) ↥P → ∀ τ ∈ r.support, (x : M) ∉ range τ) :
    ∃ ν : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) ↥P)ᶜ,
      IsRelativeFundamentalClass ν (relativeClass (manifoldBoundary (2 + 1) ↥P) wP) := by
  classical
  let g : ↥(manifoldBoundary (2 + 1) ↥P)ᶜ → ↥(manifoldBoundary (2 + 1) M)ᶜ :=
    fun x => ⟨((x : ↥P) : M), (hint x.1 x.2).2⟩
  have hg : IsOpenEmbedding g := by
    refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict ((manifoldBoundary (2 + 1) M)ᶜ)
      fun x => (hint x.1 x.2).2, ?_⟩
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, rfl⟩
    have hval : Continuous (Subtype.val : ↥(manifoldBoundary (2 + 1) M)ᶜ → M) := continuous_subtype_val
    obtain ⟨O, hOP, hO, hxO⟩ := mem_nhds_iff.1 (hint x.1 x.2).1
    obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1
      (isClosed_boundary_of_forall_exists_chart (M := ↥P)
        fun y => hPm.exists_halfSpace_chart y).isOpen_compl
    refine Filter.mem_of_superset (((hO.inter hW).preimage hval).mem_nhds
      ⟨hxO, (Set.ext_iff.1 hWeq x.1).2 x.2⟩) ?_
    rintro ⟨y, hy⟩ ⟨hyO, hyW⟩
    exact ⟨⟨⟨y, hOP hyO⟩, (Set.ext_iff.1 hWeq ⟨y, hOP hyO⟩).1 hyW⟩, rfl⟩
  have : RegularSpace ↥(manifoldBoundary (2 + 1) M)ᶜ := inferInstance
  obtain ⟨ν, hν⟩ := ROrientation.exists_map_eq g hg μ
  refine ⟨ν, (isRelativeFundamentalClass_relativeClass_iff ν _ hwb).2 fun x => ?_⟩
  let val : C(↥P, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let B : Set M := {((x : ↥P) : M)}ᶜ
  have hxP : (x : ↥P) ∉ manifoldBoundary (2 + 1) ↥P := x.2
  have hBY : (manifoldBoundary (2 + 1) M) ⊆ B := fun a ha hax => (hint x.1 hxP).2 (mem_singleton_iff.1 hax ▸ ha)
  have hval : MapsTo val ({(x : ↥P)}ᶜ) B := fun a ha hax =>
    ha (Subtype.ext (mem_singleton_iff.1 hax))
  have hwb' : ∀ τ ∈ (sbdry ↥P 2 wP).support,
      range τ ⊆ ({(x : ↥P)}ᶜ : Set _) := fun τ hτ a ha hax =>
    hxP (mem_singleton_iff.1 hax ▸ hwb τ hτ ha)
  have hPB : ∀ τ ∈ (sbdry M 2 (push val (2 + 1) wP)).support, range τ ⊆ B := by
    intro τ hτ
    rw [← push_sbdry] at hτ
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
    rintro _ ⟨t, rfl⟩
    exact hval (hwb' ρ hρ ⟨t, rfl⟩)
  have hzB : ∀ τ ∈ (sbdry M 2 z).support, range τ ⊆ B := fun τ hτ => (hz τ hτ).trans hBY
  have hsub : ∀ τ ∈ (sbdry M 2 (z - push val (2 + 1) wP)).support, range τ ⊆ B := fun τ hτ => by
    rw [map_sub] at hτ
    exact (Finset.mem_union.1 (Finsupp.support_sub hτ)).elim (hzB τ) (hPB τ)
  have hcls : relativeClass B (push val (2 + 1) wP) = localImage μ (g x) := by
    refine Eq.trans ?_ ((isRelativeFundamentalClass_relativeClass_iff μ z hz).1 hμ (g x))
    refine (sub_eq_zero.1 (Eq.trans (relativeClass_sub z _ hzB hPB).symm
      ((relativeClass_eq_zero_iff _ hsub).2 ⟨b, r, by rw [heq]; abel,
        fun τ hτ a ha hax => hr x.1 hxP τ hτ (mem_singleton_iff.1 hax ▸ ha)⟩))).symm
  -- pull the class back
  have : T1Space M := inferInstance
  obtain ⟨a, ha⟩ := (relativeHomology.bijective_map_val_compl_singleton ℤ
    (isClosed_boundary_of_forall_exists_chart fun y => hPm.exists_halfSpace_chart y) x
    isClosed_singleton (2 + 1)).2 (relativeClass ({(x : ↥P)}ᶜ) wP)
  let ι : C(↥(manifoldBoundary (2 + 1) ↥P)ᶜ, ↥P) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let ιM : C(↥(manifoldBoundary (2 + 1) M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hm : MapsTo (val.comp ι) ({x}ᶜ : Set _) B := fun a ha hax =>
    ha (Subtype.ext (Subtype.ext (mem_singleton_iff.1 hax)))
  have hg' : IsOpenEmbedding (val.comp ι) :=
    (isClosed_boundary_of_forall_exists_chart fun y => hM.exists_halfSpace_chart y
      ).isOpen_compl.isOpenEmbedding_subtypeVal.comp hg
  have hinj := (homologyAlong.bijective_map_singleton_of_isOpenEmbedding ℤ (val.comp ι) hg' x
    isClosed_singleton hm (2 + 1)).1
  suffices h : a = (ν.toFun x).val by
    rw [← ha, h]
    rfl
  apply hinj
  have h1 : ∀ u, (relativeHomology.map ℤ (val.comp ι) (subset_univ _) (subset_univ B)
      (mapsTo_univ _ _) hm (2 + 1)).hom u = (relativeHomology.map ℤ val (subset_univ _)
        (subset_univ B) (mapsTo_univ _ _) hval (2 + 1)).hom ((relativeHomology.map ℤ ι
          (subset_univ ({x}ᶜ : Set _)) (subset_univ _) (mapsTo_univ _ _)
          (mapsTo_val_compl_singleton x) (2 + 1)).hom u) := fun u =>
    congrArg (fun φ => φ.hom u) (relativeHomology.map_comp ℤ ι val (subset_univ ({x}ᶜ : Set _))
      (subset_univ ({(x : ↥P)}ᶜ : Set _)) (subset_univ B) (mapsTo_univ _ univ)
      (mapsTo_val_compl_singleton x) (mapsTo_univ _ univ) hval (2 + 1))
  have hmg : MapsTo (⟨g, hg.continuous⟩ : C(_, ↥(manifoldBoundary (2 + 1) M)ᶜ)) ({x}ᶜ : Set _) ({g x}ᶜ : Set ↥(manifoldBoundary (2 + 1) M)ᶜ) :=
    fun a ha hax => ha (hg.injective (mem_singleton_iff.1 hax))
  refine ((h1 a).trans ?_).trans (congrArg (fun φ => φ.hom (ν.toFun x).val)
    (relativeHomology.map_comp ℤ (⟨g, hg.continuous⟩ : C(_, ↥(manifoldBoundary (2 + 1) M)ᶜ)) ιM (subset_univ _)
      (subset_univ ({g x}ᶜ : Set ↥(manifoldBoundary (2 + 1) M)ᶜ)) (subset_univ B) (mapsTo_univ _ _) hmg (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton (g x)) (2 + 1))).symm
  refine (congrArg _ ha).trans ?_
  rw [map_relativeClass val hval wP hwb', hcls]
  exact congrArg _ (hν x).symm


/-- **A fundamental chain cut along tori.**  For a fundamental chain `z` of `M` there are chains
in the pieces, each with boundary in the boundary of its piece and fundamental for an
orientation of it, whose sum differs from `z` by a boundary and a chain of simplices each lying
in the slab or in the boundary of `M`. -/
theorem exists_cut_chain (hbd : HasToroidalBoundary M) {N : Set M} {k : ℕ}
    (eS : S ≃ₜ Fin k × (Circle × Circle)) (hc : IsOpenEmbedding c) (hc0 : ∀ x : S, c (x, 0) = x)
    (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hNdef : N = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (Ps : Set (Set M)) [Fintype Ps] (hPs : Ps = {P | ∃ x ∈ N, P = connectedComponentIn N x})
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ) (z : SChain M (2 + 1))
    (hz : ∀ τ ∈ (sbdry M 2 z).support, range τ ⊆ manifoldBoundary (2 + 1) M)
    (hμ : IsRelativeFundamentalClass μ (relativeClass (manifoldBoundary (2 + 1) M) z)) :
    ∃ (w : ∀ P : Ps, SChain ↥(P : Set M) (2 + 1)) (v : SChain M (2 + 1)) (b : SChain M (2 + 2)),
      z = (∑ P : Ps, push ⟨Subtype.val, continuous_subtype_val⟩ (2 + 1) (w P)) + v +
        sbdry M (2 + 1) b ∧
      (∀ τ ∈ v.support, range τ ⊆ manifoldBoundary (2 + 1) M ∨
        range τ ⊆ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∧
      ∀ P : Ps,
        (∀ τ ∈ (sbdry ↥(P : Set M) 2 (w P)).support,
          range τ ⊆ manifoldBoundary (2 + 1) ↥(P : Set M)) ∧
        ∃ ν : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) ↥(P : Set M))ᶜ,
          IsRelativeFundamentalClass ν
            (relativeClass (manifoldBoundary (2 + 1) ↥(P : Set M)) (w P)) := by
  classical
  subst hPs
  have hN : IsCutAlong S N := ⟨c, hc, hc0, hcl, hNdef⟩
  have : CompactSpace S := eS.symm.compactSpace
  obtain ⟨w, v, b, heq, hv, hwY⟩ := exists_chain_split (isCompact_iff_compactSpace.2 this) hc
    hNdef (notMem_boundary_band eS hc) z hz
  refine ⟨w, v, b, heq, hv, fun P => ?_⟩
  obtain ⟨x₀, hx₀, hPdef⟩ := P.2
  have hint : ∀ x : ↥(P : Set M), x ∉ manifoldBoundary (2 + 1) ↥(P : Set M) →
      (P : Set M) ∈ 𝓝 (x : M) ∧ (x : M) ∉ manifoldBoundary (2 + 1) M := by
    obtain ⟨P, hP⟩ := P
    obtain rfl : P = connectedComponentIn N x₀ := hPdef
    exact piece_interior hM hbd eS hN hx₀
  have hPN : (P : Set M) ⊆ N := hPdef.trans_subset (connectedComponentIn_subset N x₀)
  have hslabP : ∀ x : ↥(P : Set M), x ∉ manifoldBoundary (2 + 1) ↥(P : Set M) →
      (x : M) ∉ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
    intro x hx hs
    obtain ⟨p, hp, hpx⟩ := hs
    have hq : (x : M) ∈ closure Nᶜ := by
      rw [← hpx, hNdef, compl_compl]
      refine hc.continuous.continuousAt.continuousWithinAt.mem_closure_image ?_
      refine closure_mono (s := univ ×ˢ Ioo (-1 : ℝ) 1) (fun q hq => hq.2) ?_
      rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
      exact ⟨mem_univ _, hp⟩
    rw [closure_compl] at hq
    exact hq (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (hint x hx).1 hPN))
  have hwb : ∀ τ ∈ (sbdry ↥(P : Set M) 2 (w P)).support,
      range τ ⊆ manifoldBoundary (2 + 1) ↥(P : Set M) := by
    rintro τ hτ _ ⟨t, rfl⟩
    by_contra hnot
    exact (hwY P τ hτ t).elim (hint _ hnot).2 (hslabP _ hnot)
  refine ⟨hwb, exists_rOrientation_piece hM ((cutPieces_of_isCutAlong hM hbd eS hN).2 P P.2).2.1
    hint μ z hz hμ (w P) hwb ((∑ Q ∈ Finset.univ.erase P,
      push ⟨Subtype.val, continuous_subtype_val⟩ (2 + 1) (w Q)) + v) b ?_ fun x hx τ hτ => ?_⟩
  · conv_lhs => rw [heq, ← Finset.add_sum_erase _ _ (Finset.mem_univ P)]
    abel
  · rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
    · obtain ⟨Q, hQ, hQ'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
      obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hQ')
      rintro ⟨t, ht⟩
      obtain ⟨y, hy, hQdef⟩ := Q.2
      refine (Finset.mem_erase.1 hQ).1 (Subtype.ext ?_)
      have hxQ : (x : M) ∈ connectedComponentIn N y := hQdef ▸ ht ▸ (ρ t).2
      have hxP : (x : M) ∈ connectedComponentIn N x₀ := hPdef ▸ x.2
      rw [hQdef, hPdef, connectedComponentIn_eq hxQ, connectedComponentIn_eq hxP]
    · exact fun hxt => (hv τ h).elim (fun h' => (hint x hx).2 (h' hxt))
        fun h' => hslabP x hx (h' hxt)

end Manifold3.Additivity
