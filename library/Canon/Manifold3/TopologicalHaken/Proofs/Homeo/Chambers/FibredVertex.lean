/-
The data of a fibred vertex, carried into the tree of an extended group.
-/
import Canon.Lemmas.LowDimensionalTopology.Mirror.Group
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceTori

/-!
# Fibred vertices

At a vertex with a fibre of the tree of a decomposition the stabiliser is a bordered Seifert group
with the fibre at the fibre, and its boundary subgroups fix neighbours, one in each orbit.  If the
group is the even part of a larger group that acts on a tree with these neighbours, and the
stabiliser there is a mirror group, the even part of the mirror group has the same data.

## Main results

* `LowDimensionalTopology.Chambers.exists_fibredVertex`: the data at the vertex.
* `LowDimensionalTopology.Chambers.exists_evenVertex`: the data in the larger group.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut manifoldBoundary)
open LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Chambers

section Transfer

variable {O : Type} [Group O] {W : Type} [MulAction O W] {P : Type} [Group P] {V : Type}
  [MulAction P V] {χ : O →* Multiplicative (ZMod 2)} {i : P →* O}

/-- **The even part of a mirror group at a vertex carries the data of the old vertex.** -/
theorem exists_evenVertex (hi : Injective i) (hker : i.range = χ.ker) {S : SimpleGraph V}
    {T : SimpleGraph W} {ι : V → W} {v : V} (hstab : ∀ p : P, i p • ι v = ι v ↔ p • v = v)
    {ν : V → W} (hν : ∀ a, S.Adj v a → T.Adj (ι v) (ν a))
    (hνinj : ∀ a b, S.Adj v a → S.Adj v b → ν a = ν b → a = b)
    (hνsurj : ∀ z, T.Adj (ι v) z → ∃ a, S.Adj v a ∧ ν a = z)
    (hνsmul : ∀ (p : P) a, p • v = v → i p • ν a = ν (p • a))
    (hS : ∀ (p : P) a, p • v = v → S.Adj v a → S.Adj v (p • a))
    {G J : Type} [Group G] {H : J → Subgroup G} (Φ : MirrorGroup H ≃* stabilizer O (ι v))
    (hΦ : ∀ a, χ (Φ a : O) = MirrorGroup.parity H a)
    {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}
    (e : stabilizer P v ≃* BorderedGroup ε g n α β) {t : P}
    (ht : ∀ k : stabilizer P v, (k : P) = t → e k = fibre ∨ e k = fibre⁻¹) (htv : t • v = v)
    (a : Fin n → V) (ha : ∀ j, S.Adj v (a j))
    (hfix : ∀ j (k : stabilizer P v), (k : P) • a j = a j ↔ e k ∈ peripheralSubgroup j)
    (hinj : ∀ j j' (k : stabilizer P v), (k : P) • a j = a j' → j = j')
    (hcov : ∀ z, S.Adj v z → ∃ j, ∃ k : stabilizer P v, (k : P) • a j = z) :
    ∃ (e' : ↥(MirrorGroup.parity H).ker ≃* BorderedGroup ε g n α β) (y : Fin n → W),
      ((Φ (e'.symm fibre : MirrorGroup H) : O) = i t ∨
        (Φ (e'.symm fibre : MirrorGroup H) : O) = (i t)⁻¹) ∧
      (∀ j, T.Adj (ι v) (y j)) ∧
      (∀ (j : Fin n) (b : ↥(MirrorGroup.parity H).ker),
        (Φ (b : MirrorGroup H) : O) • y j = y j ↔ e' b ∈ peripheralSubgroup j) ∧
      (∀ (j j' : Fin n) (b : ↥(MirrorGroup.parity H).ker),
        (Φ (b : MirrorGroup H) : O) • y j = y j' → j = j') ∧
      ∀ z, T.Adj (ι v) z →
        ∃ j, ∃ b : ↥(MirrorGroup.parity H).ker, (Φ (b : MirrorGroup H) : O) • y j = z := by
  have hev : ∀ k : stabilizer P v, ∃ b : ↥(MirrorGroup.parity H).ker,
      (Φ (b : MirrorGroup H) : O) = i k := fun k => by
    refine ⟨⟨Φ.symm ⟨i k, (hstab _).2 k.2⟩, ?_⟩, by rw [Φ.apply_symm_apply]⟩
    rw [MonoidHom.mem_ker, ← hΦ, Φ.apply_symm_apply]
    exact MonoidHom.mem_ker.1 (hker ▸ ⟨k, rfl⟩)
  choose b hb using hev
  have hinjb : Injective b := fun k k' hk => Subtype.ext (hi (by rw [← hb, ← hb, hk]))
  have hsurjb : Surjective b := fun c => by
    obtain ⟨p, hp⟩ : (Φ (c : MirrorGroup H) : O) ∈ i.range :=
      hker ▸ MonoidHom.mem_ker.2 ((hΦ _).trans c.2)
    refine ⟨⟨p, (hstab p).1 (hp ▸ (Φ (c : MirrorGroup H)).2)⟩, Subtype.ext ?_⟩
    exact Φ.injective (Subtype.ext ((hb _).trans hp))
  let β' : stabilizer P v →* ↥(MirrorGroup.parity H).ker :=
    MonoidHom.mk' b fun k k' => Subtype.ext (Φ.injective (Subtype.ext (by
      simp only [Subgroup.coe_mul, map_mul, hb])))
  let E := MulEquiv.ofBijective β' ⟨hinjb, hsurjb⟩
  have hE : ∀ k, (Φ (E k : MirrorGroup H) : O) = i k := hb
  have hk : ∀ c, ∃ k, E k = c ∧ (E.symm.trans e) c = e k := fun c =>
    ⟨E.symm c, E.apply_symm_apply c, rfl⟩
  have hsmul : ∀ j (k : stabilizer P v),
      (Φ (E k : MirrorGroup H) : O) • ν (a j) = ν ((k : P) • a j) := fun j k => by
    rw [hE, hνsmul _ _ k.2]
  refine ⟨E.symm.trans e, ν ∘ a, ?_, fun j => hν _ (ha j), fun j c => ?_, fun j j' c hc => ?_,
    fun z hz => ?_⟩
  · have h1 : ∀ k : stabilizer P v, e k = fibre →
        (Φ ((E.symm.trans e).symm fibre : MirrorGroup H) : O) = i k := fun k hk => by
      rw [← hk, MulEquiv.symm_trans_apply, e.symm_apply_apply, MulEquiv.symm_symm, hE]
    rcases ht ⟨t, htv⟩ rfl with h2 | h2
    · exact .inl (h1 _ h2)
    · refine .inr ((h1 ⟨t, htv⟩⁻¹ (by rw [map_inv, h2, inv_inv])).trans ?_)
      rw [Subgroup.coe_inv, map_inv]
  · obtain ⟨k, rfl, hc⟩ := hk c
    rw [hc, ← hfix, comp_apply, hsmul]
    exact ⟨fun h => hνinj _ _ (hS _ _ k.2 (ha j)) (ha j) h, fun h => by rw [h]⟩
  · obtain ⟨k, rfl, -⟩ := hk c
    rw [comp_apply, hsmul] at hc
    exact hinj j j' k (hνinj _ _ (hS _ _ k.2 (ha j)) (ha j') hc)
  · obtain ⟨u, hu, rfl⟩ := hνsurj z hz
    obtain ⟨j, k, rfl⟩ := hcov u hu
    exact ⟨j, E k, hsmul j k⟩

end Transfer

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] {x₀ : M} {C : TwoSidedCut M}

/-- **The data of a vertex with a fibre.** -/
theorem exists_fibredVertex (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbdM : (𝓡∂ 3).boundary M = ∅) {𝒯 : Set (Set M)}
    (h : Manifold3.IsTorusDecomposition (𝓡∂ 3) 𝒯) (hne : 𝒯.Nonempty) (hC : C.surface = ⋃₀ 𝒯)
    {F : FibrationChoice M} {v : Piece x₀ C.surfaceᶜ} {t : FundamentalGroup M x₀}
    (ht : IsVertexFibre C F v t) :
    ∃ (ε : Bool) (g r n : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ)
      (e : stabilizer (FundamentalGroup M x₀) v ≃* BorderedGroup ε g n α β)
      (a : Fin n → Piece x₀ C.surfaceᶜ),
      0 < n ∧ (ε = false → g ≠ 0) ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      t • v = v ∧
      (∀ k : stabilizer (FundamentalGroup M x₀) v, (k : FundamentalGroup M x₀) = t →
        e k = fibre ∨ e k = fibre⁻¹) ∧
      (∀ j, (C.graph x₀).Adj v (a j)) ∧
      (∀ j (k : stabilizer (FundamentalGroup M x₀) v),
        (k : FundamentalGroup M x₀) • a j = a j ↔ e k ∈ peripheralSubgroup j) ∧
      (∀ j j' (k : stabilizer (FundamentalGroup M x₀) v),
        (k : FundamentalGroup M x₀) • a j = a j' → j = j') ∧
      ∀ z, (C.graph x₀).Adj v z →
        ∃ j, ∃ k : stabilizer (FundamentalGroup M x₀) v, (k : FundamentalGroup M x₀) • a j = z := by
  have htv := ht.smul_self hM hirr hbdM h hne hC
  obtain ⟨x, hx, γ, hP, u, rfl, hu, rfl⟩ := ht
  have hX := (piece_facts hM hirr hbdM h hne hC hx).1
  obtain ⟨ε, g, r, n, α, β, φ, e₀, hn, hg, hα, hco, hφ, hdisj, hcov, -, hfib, hper⟩ :=
    exists_borderedGroup hX (F _ hP) (pieceBase hx)
  choose p hp using hper
  rw [TopManifold.boundary_eq_other_of_other hX.isOrientableManifold.1] at hcov
  obtain ⟨w, hw, hwinj, hwcov⟩ := exists_planes_of_tori φ hφ hdisj hcov (1, 1) p
  obtain ⟨f, hfadj, hfinj, hfsurj, hfequiv⟩ := exists_planes_of_rep hM hirr hbdM h hne hC hx γ
  have hinj := pieceHom_injective hM hirr hbdM h hne hC hx γ
  set v := Piece.of (cutSet_subset_compl C hx) (qmk γ)
  let k : stabilizer (FundamentalGroup M x₀) v ≃* FundamentalGroup ↥(piece C x) (pieceBase hx) :=
    (MulEquiv.subgroupCongr (range_pieceHom hx γ).symm).trans (MonoidHom.ofInjective hinj).symm
  have hk : ∀ a, pieceHom hx γ (k a) = a := fun a =>
    congrArg Subtype.val ((MonoidHom.ofInjective hinj).apply_symm_apply _)
  have hsmul : ∀ j (a : stabilizer (FundamentalGroup M x₀) v),
      (a : FundamentalGroup M x₀) • f (w j) = f (k a • w j) := fun j a => by rw [hfequiv, hk]
  refine ⟨ε, g, r, n, α, β, k.trans e₀, fun j => f (w j), hn, hg, hα, hco, htv,
    fun a ha => ?_, fun j => hfadj _, fun j a => ?_, fun j j' a ha => ?_, fun z hz => ?_⟩
  · rw [MulEquiv.trans_apply, show k a = u from hinj ((hk a).trans ha)]
    exact hfib u hu
  · rw [hsmul, hfinj.eq_iff, ← mem_stabilizer_iff, hw, MulEquiv.trans_apply, ← hp j,
      ← Subgroup.map_map, Subgroup.mem_map_equiv (f := e₀)]
    exact iff_of_eq (congrArg (· ∈ _) (e₀.symm_apply_apply _).symm)
  · exact hwinj j j' (k a) (hfinj (by rw [← hsmul, ha]))
  · obtain ⟨q, rfl⟩ := hfsurj z hz
    obtain ⟨j, g', rfl⟩ := hwcov q
    exact ⟨j, ⟨pieceHom hx γ g', mem_stabilizer_iff.2 (pieceHom_smul hx γ g')⟩,
      (hfequiv g' (w j)).symm⟩

end LowDimensionalTopology.Chambers

end
