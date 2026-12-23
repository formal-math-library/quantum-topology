/-
Models of the small vertices whose stabiliser is the group of a chamber.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.Marks
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.MoebiusChamber
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallKindModelled
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallVertexModel
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.StandardModels

/-!
# Small chambers

In a rigid splitting let the stabiliser of a small vertex be the mirror group of a chamber, with
the edge to a neighbour marked evenly.  A toral edge group without odd elements about it gives a
Klein vertex, one with odd elements a mirrored cusp, as its elements lie below up to conjugation,
and an annular one a Moebius vertex.  The model has one glued end and the data that make the
models of the splitting standard.

## Main results

* `LowDimensionalTopology.Refuter.exists_vertexModel_small`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.Splitting MulAction DihedralGroup

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {small : Set X} {fibre : X → O} {s a : X}

/-- A mark with a range of index two, and an element that moves the neighbour. -/
theorem smallVertex_edge (h : IsRigidSplitting χ.ker T small fibre) (hs : s ∈ small)
    (hsa : T.Adj s a)
    {E : Subgroup (stabilizer O s)} (hE : ∀ g : stabilizer O s, g ∈ E ↔ (g : O) • a = a) :
    E.index = 2 ∧ (∃ g : stabilizer O s, (g : O) • a ≠ a) ∧
      ∀ y, T.Adj s y → ∃ g : stabilizer O s, (g : O) • a = y := by
  obtain ⟨u, w, -, -, huw, hiff, g₀, hg₀, hgu⟩ := h.small_nbrs s hs
  obtain ⟨g, hga, htwo⟩ : ∃ g : stabilizer O s, (g : O) • a ≠ a ∧
      ∀ z, T.Adj s z → z = a ∨ z = (g : O) • a := by
    rcases (hiff a).1 hsa with rfl | rfl
    · exact ⟨⟨g₀, hg₀⟩, fun e => huw (e.symm.trans hgu), fun z hz => hgu ▸ (hiff z).1 hz⟩
    · have e : g₀⁻¹ • a = u := inv_smul_eq_iff.2 hgu.symm
      exact ⟨⟨g₀, hg₀⟩⁻¹, fun e' => huw (e.symm.trans e'),
        fun z hz => (show ((⟨g₀, hg₀⟩⁻¹ : stabilizer O s) : O) • a = u from e) ▸
          ((hiff z).1 hz).symm⟩
  refine ⟨Subgroup.index_eq_two_iff_exists_notMem_and'.2 ⟨g⁻¹, fun e => hga ((hE g).1
    (inv_mem_iff.1 e)), fun k => ?_⟩, ⟨g, hga⟩, fun y hy => (htwo y hy).elim
      (fun e => ⟨1, by rw [e, Subgroup.coe_one, one_smul]⟩) fun e => ⟨g, e.symm⟩⟩
  have hk := h.preservesAdj (k : O) hsa
  rw [mem_stabilizer_iff.1 k.2] at hk
  rcases htwo _ hk with e | e
  · exact Or.inr ((hE k).2 e)
  · exact Or.inl ((hE _).2 (by rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, e, inv_smul_smul]))

/-- An element that acts on the translations of an end as an element of it does so in a model. -/
theorem VertexModel.exists_conj {M : VertexModel T χ s} {m : MarkedEnd (stabilizer O s)}
    (hm : (M.vertex.mark 0).map M.equiv.toMonoidHom = m)
    (hc : ∃ k, k ∉ m.range ∧ ∃ c ∈ m.range,
      ∀ z ∈ m.range, χ (z : O) = 1 → k * z * k⁻¹ = c * z * c⁻¹) :
    ∃ k, k ∉ (M.vertex.mark 0).range ∧ ∃ c ∈ (M.vertex.mark 0).range,
      ∀ z ∈ (M.vertex.mark 0).range, M.vertex.parity z = 1 → k * z * k⁻¹ = c * z * c⁻¹ := by
  subst hm
  rw [MarkedEnd.range_map] at hc
  obtain ⟨k, hk, c, hc', hkc⟩ := hc
  rw [Subgroup.mem_map_equiv] at hk hc'
  refine ⟨_, hk, _, hc', fun z hz hz1 => ?_⟩
  have := congrArg M.equiv.symm (hkc (M.equiv z) (Subgroup.mem_map_of_mem _ hz)
    ((M.parity_eq z).symm.trans hz1))
  simpa using this

/-- Nontrivial signs multiply to one. -/
theorem mul_eq_one_of_odd {x y : Multiplicative (ZMod 2)} (hx : x ≠ 1) (hy : y ≠ 1) :
    x * y = 1 := by
  revert x y
  decide

variable (h : IsRigidSplitting χ.ker T small fibre) (hs : s ∈ small) (hsa : T.Adj s a)
include h hs hsa

/-- **A small vertex without odd elements has the model of a Klein vertex.** -/
theorem exists_vertexModel_small_klein {m : TorusEnd →* stabilizer O s}
    (hinj : Function.Injective m)
    (hrange : ∀ g : stabilizer O s, g ∈ m.range ↔ (g : O) • a = a)
    (hK : ∀ g : stabilizer O s, χ g = 1) (hnc : ∃ g k : stabilizer O s, ¬ Commute g k) :
    ∃ M : VertexModel T χ s, M.vertex.ends = [0] ∧ M.glued = [0] ∧ M.edge 0 = a ∧
      M.vertex.fibre = 1 ∧
      (∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small) ∧
      IsSmallVertexKind M.vertex (∀ g : stabilizer O s, χ g = 1) ∧
      (∀ e ∈ M.vertex.ends, ∀ g, g ∉ (M.vertex.mark e).range → ∀ i j,
        g * coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j)) ∧
      (M.vertex.mark 0).isLeft = true := by
  obtain ⟨hidx, -, hcover⟩ := smallVertex_edge h hs hsa hrange
  obtain ⟨x, t, hKl⟩ := (isLatticeBasis_range hinj).exists_isKleinVertex hidx
    (fun z hz => Subtype.ext (h.torsionFree z.1 (hK z) 2 two_pos (by
      rw [pow_two]; exact congrArg Subtype.val hz))) hnc
  obtain ⟨m', ⟨hm0, hm1⟩, -⟩ := existsUnique_torusMark hKl.basis.commute
  have hm : m'.range = m.range := Subgroup.ext fun z => by
    rw [hKl.basis.mem_iff z]
    exact ⟨fun ⟨v, hv⟩ => ⟨v.toAdd 0, v.toAdd 1, by
        rw [← hv, ← hm0, ← hm1, ← map_zpow m', ← map_zpow m', ← map_mul m']
        exact congrArg m' (Fibred.torusEnd_eq v)⟩,
      fun ⟨i, j, e⟩ => ⟨firstVec ^ i * secondVec ^ j, by
        rw [map_mul, map_zpow, map_zpow, e, ← hm0, ← hm1]; rfl⟩⟩
  rw [← hm] at hKl
  obtain ⟨M, -, hends, hglued, he, hfib, hmir, hmk, hstd, hconj⟩ := exists_vertexModel_klein
    (⟨hKl.injective hm0 hm1, hsa, fun g => by rw [← hrange g, ← hm]; rfl, hcover⟩ :
      IsEdgeMark T (.inl m') a) hKl hm0 hm1 fun g hg => hK ⟨g, hg⟩
  refine ⟨M, hends, hglued, he, hfib, hstd,
    isSmallVertexKind_klein hends hfib hK hmir hKl hm0 hm1 hmk fun g hg => hK ⟨g, hg⟩, hconj, ?_⟩
  rcases hm0' : M.vertex.mark 0 with ι | ι
  · rfl
  · rw [hm0', MarkedEnd.map] at hmk
    exact absurd hmk (by simp)

/-- With an odd element about, a toral edge of even elements fills the even part. -/
theorem mem_range_iff_even {m : TorusEnd →* stabilizer O s} (hev : ∀ y, χ (m y : O) = 1)
    (hrange : ∀ g : stabilizer O s, g ∈ m.range ↔ (g : O) • a = a) {x : stabilizer O s}
    (hx : χ (x : O) ≠ 1) : ∀ g : stabilizer O s, χ g = 1 ↔ g ∈ m.range := by
  obtain ⟨hidx, -, -⟩ := smallVertex_edge h hs hsa hrange
  have hE : (χ.comp (stabilizer O s).subtype).ker.index = 2 :=
    Subgroup.index_eq_two_iff_exists_notMem_and'.2 ⟨x, hx, fun k => by
      by_cases hk : χ (k : O) = 1
      · exact Or.inr hk
      · refine Or.inl (show χ (x * k : stabilizer O s) = 1 from ?_)
        rw [Subgroup.coe_mul, map_mul, mul_eq_one_of_odd hx hk]⟩
  have := MirrorGroup.eq_of_le_of_index_two (A := m.range)
    (B := (χ.comp (stabilizer O s).subtype).ker) (by rintro _ ⟨y, rfl⟩; exact hev y) hidx hE
  exact fun g => this ▸ Iff.rfl

variable {G ι : Type} [Group G] {H : ι → Subgroup G} (e : MirrorGroup H ≃* stabilizer O s)
  (he : ∀ z, χ (e z : O) = MirrorGroup.parity H z)
include he

omit hs hsa in
/-- Even elements below have no torsion. -/
theorem eq_one_of_isOfFinOrder_small {z : MirrorGroup H} (hz : MirrorGroup.parity H z = 1)
    (hfin : IsOfFinOrder z) : z = 1 := by
  obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  refine e.injective (Subtype.ext ?_)
  rw [map_one, Subgroup.coe_one]
  exact h.torsionFree _ ((he z).trans hz) n hn (by rw [← Subgroup.coe_pow, ← map_pow, hn1]; simp)

/-- **A small vertex with odd elements and a toral edge has the model of a mirrored cusp.** -/
theorem exists_vertexModel_small_cusp {m : TorusEnd →* stabilizer O s}
    (hinj : Function.Injective m) (hev : ∀ y, χ (m y : O) = 1)
    (hrange : ∀ g : stabilizer O s, g ∈ m.range ↔ (g : O) • a = a)
    (hwall : ∃ c, ∀ g ∈ m.range, c⁻¹ * e.symm g * c ∈ (MirrorGroup.incl H).range)
    (hodd : ¬ ∀ g : stabilizer O s, χ g = 1) :
    ∃ M : VertexModel T χ s, M.vertex.ends = [0] ∧ M.glued = [0] ∧ M.edge 0 = a ∧
      M.vertex.fibre = 1 ∧
      (∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small) ∧
      IsSmallVertexKind M.vertex (∀ g : stabilizer O s, χ g = 1) ∧
      ∃ k, k ∉ (M.vertex.mark 0).range ∧ ∃ c ∈ (M.vertex.mark 0).range,
        ∀ z ∈ (M.vertex.mark 0).range, M.vertex.parity z = 1 → k * z * k⁻¹ = c * z * c⁻¹ := by
  obtain ⟨x, hx⟩ := not_forall.1 hodd
  obtain ⟨hidx, -, hcover⟩ := smallVertex_edge h hs hsa hrange
  have hker := mem_range_iff_even h hs hsa hev hrange hx
  -- the even elements lie below
  obtain ⟨c, hc⟩ := hwall
  have heven : ∀ y, MirrorGroup.parity H y = 1 → y ∈ (MirrorGroup.incl H).range := fun y hy => by
    have := hc (e (c * y * c⁻¹)) ((hker _).1 (by rw [he, map_mul, map_mul, map_inv, hy]; simp))
    rwa [e.symm_apply_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
      inv_mul_cancel_right] at this
  have hG : ∀ g : G, g * g = 1 → g = 1 := fun g hg =>
    MirrorGroup.injective_incl H ((eq_one_of_isOfFinOrder_small h e he
      (MirrorGroup.parity_incl H g) (isOfFinOrder_iff_pow_eq_one.2
        ⟨2, two_pos, by rw [pow_two, ← map_mul, hg, map_one]⟩)).trans (map_one _).symm)
  obtain ⟨j, hj⟩ := MirrorGroup.exists_isMirroredCusp_of_even hG
    (x := e.symm x) (by rw [← he, e.apply_symm_apply]; exact hx) heven
  have hm : m.range = (MirrorGroup.incl H).range.map e.toMonoidHom := Subgroup.ext fun g => by
    rw [Subgroup.mem_map_equiv, ← hker, ← e.apply_symm_apply g, he, e.symm_apply_apply]
    exact ⟨heven _, fun ⟨y, hy⟩ => hy ▸ MirrorGroup.parity_incl H y⟩
  have hC := hj.map e
  rw [← hm] at hC
  obtain ⟨M, -, hends, hglued, hedge, hfib, -, -, hmk, hstd⟩ :=
    exists_vertexModel_cusp (⟨hinj, hsa, hrange, hcover⟩ : IsEdgeMark T (.inl m) a) hC hker
  refine ⟨M, hends, hglued, hedge, hfib, hstd,
    isSmallVertexKind_cusp hends hfib hodd hinj hC hmk hker, VertexModel.exists_conj hmk
      ⟨_, hC.not_mem, 1, one_mem _, fun z hz _ => ?_⟩⟩
  rw [(hC.commute z hz).eq, mul_inv_cancel_right, one_mul, inv_one, mul_one]

/-- **A small vertex with an annular edge has the model of a Moebius vertex.** -/
theorem exists_vertexModel_small_moebius {m : AnnulusEnd →* stabilizer O s}
    (hinj : Function.Injective m) (hev : IsEvenEnd (χ.comp (stabilizer O s).subtype) (.inr m))
    (hrange : ∀ g : stabilizer O s, g ∈ m.range ↔ (g : O) • a = a)
    (hnc : (∃ g : stabilizer O s, χ g = 1 ∧ (g : O) • a ≠ a) →
      ∃ g k : stabilizer O s, χ g = 1 ∧ χ k = 1 ∧ ¬ Commute g k) :
    ∃ M : VertexModel T χ s, M.vertex.ends = [0] ∧ M.glued = [0] ∧ M.edge 0 = a ∧
      M.vertex.fibre = 1 ∧
      (∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small) ∧
      IsSmallVertexKind M.vertex (∀ g : stabilizer O s, χ g = 1) ∧
      ∃ k, k ∉ (M.vertex.mark 0).range ∧ ∃ c ∈ (M.vertex.mark 0).range,
        ∀ z ∈ (M.vertex.mark 0).range, M.vertex.parity z = 1 → k * z * k⁻¹ = c * z * c⁻¹ := by
  obtain ⟨hidx, ⟨g₁, hg₁⟩, hcover⟩ := smallVertex_edge h hs hsa hrange
  have hne : ∀ i, χ (m (1, sr i) : O) ≠ 1 := fun i e' => by
    have := (hev.2 i).symm.trans e'
    exact absurd this (by decide)
  obtain ⟨g, k, hg, hk, hgk⟩ := hnc (by
    by_cases h1 : χ (g₁ : O) = 1
    · exact ⟨g₁, h1, hg₁⟩
    · refine ⟨g₁ * m (1, sr 0), by rw [Subgroup.coe_mul, map_mul, mul_eq_one_of_odd h1 (hne 0)], ?_⟩
      rw [Subgroup.coe_mul, mul_smul, (hrange _).1 ⟨_, rfl⟩]
      exact hg₁)
  set μ := e.symm.toMonoidHom.comp m
  have hμp : ∀ z, MirrorGroup.parity H (μ z) = χ (m z : O) := fun z => by
    rw [← he]
    simp [μ]
  obtain ⟨κ, t, hκ, hκr, hκ1, hκ2⟩ := MirrorGroup.exists_isMoebiusVertex_of_annulus (μ := μ)
    (e.symm.injective.comp hinj) (fun t => (hμp _).trans (hev.1 t))
    (fun i => (hμp _).symm ▸ hne i)
    (by rw [MonoidHom.range_comp]; exact (Subgroup.index_map_equiv _ e.symm).trans hidx)
    (fun x hx => eq_one_of_isOfFinOrder_small h e he hx)
    ⟨e.symm g, e.symm k, by rw [← he, e.apply_symm_apply, hg],
      by rw [← he, e.apply_symm_apply, hk],
      fun hc => hgk (by simpa using hc.map e.toMonoidHom)⟩
  set m' := e.toMonoidHom.comp κ
  have hm : m'.range = m.range := by
    rw [MonoidHom.range_comp, hκr, ← MonoidHom.range_comp, ← MonoidHom.comp_assoc]
    congr 1
    ext x
    simp
  have hev' : IsEvenEnd (χ.comp (stabilizer O s).subtype) (.inr m') :=
    ⟨fun t => (he _).trans (hκ1 t), fun i => (he _).trans (hκ2 i)⟩
  have hne' : ∀ i, χ (m' (1, sr i) : O) ≠ 1 := fun i e' => by
    have := (hev'.2 i).symm.trans e'
    exact absurd this (by decide)
  have hM : IsMoebiusVertex m' (e t) := hκ.map e
  obtain ⟨M, -, hends, hglued, hedge, hfib, hmir, hmir0, hmk, hstd⟩ := exists_vertexModel_moebius
    (⟨e.injective.comp hκ.injective, hsa, fun g => by rw [← hrange g, ← hm]; rfl, hcover⟩ :
      IsEdgeMark T (.inr m') a) hM hne'
  exact ⟨M, hends, hglued, hedge, hfib, hstd,
    isSmallVertexKind_moebius hends hfib (fun hK => hne' 0 (hK _)) hmir hM hmir0 hmk hne',
    VertexModel.exists_conj hmk (exists_conj_of_isMoebiusVertex hM hev')⟩

/-- **A small vertex whose stabiliser is the group of a chamber has a small model**: with one
glued end at the neighbour, standard, of Klein type exactly without odd elements, and else with an
outside element that acts on the translations of the end as an element of it.  At a toral edge
the edge group lies below up to conjugation, and an even element that moves the neighbour makes
the even part noncommutative. -/
theorem exists_vertexModel_small {m : MarkedEnd (stabilizer O s)} (hinj : m.Injective)
    (hev : IsEvenEnd (χ.comp (stabilizer O s).subtype) m)
    (hrange : ∀ g : stabilizer O s, g ∈ m.range ↔ (g : O) • a = a)
    (hwall : m.isLeft = true →
      ∃ c, ∀ g ∈ m.range, c⁻¹ * e.symm g * c ∈ (MirrorGroup.incl H).range)
    (hnc : (∃ g : stabilizer O s, χ g = 1 ∧ (g : O) • a ≠ a) →
      ∃ g k : stabilizer O s, χ g = 1 ∧ χ k = 1 ∧ ¬ Commute g k) :
    ∃ M : VertexModel T χ s, M.vertex.ends = [0] ∧ M.glued = [0] ∧ M.edge 0 = a ∧
      M.vertex.fibre = 1 ∧
      (∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small) ∧
      IsSmallVertexKind M.vertex (∀ g : stabilizer O s, χ g = 1) ∧
      ((∀ g : stabilizer O s, χ g = 1) → ∀ e ∈ M.vertex.ends, ∀ g,
        g ∉ (M.vertex.mark e).range → ∀ i j,
          g * coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j)) ∧
      (((∀ g : stabilizer O s, χ g = 1) ∧ (M.vertex.mark 0).isLeft = true) ∨
        ∃ k, k ∉ (M.vertex.mark 0).range ∧ ∃ c ∈ (M.vertex.mark 0).range,
          ∀ z ∈ (M.vertex.mark 0).range, M.vertex.parity z = 1 →
            k * z * k⁻¹ = c * z * c⁻¹) := by
  rcases m with m | m
  · by_cases hK : ∀ g : stabilizer O s, χ g = 1
    · obtain ⟨-, ⟨g₁, hg₁⟩, -⟩ := smallVertex_edge h hs hsa hrange
      obtain ⟨g, k, -, -, hgk⟩ := hnc ⟨g₁, hK g₁, hg₁⟩
      obtain ⟨M, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        exists_vertexModel_small_klein h hs hsa hinj hrange hK ⟨g, k, hgk⟩
      exact ⟨M, h1, h2, h3, h4, h5, h6, fun _ => h7, Or.inl ⟨hK, h8⟩⟩
    · obtain ⟨M, h1, h2, h3, h4, h5, h6, h7⟩ :=
        exists_vertexModel_small_cusp h hs hsa e he hinj hev hrange (hwall rfl) hK
      exact ⟨M, h1, h2, h3, h4, h5, h6, fun hc => absurd hc hK, Or.inr h7⟩
  · obtain ⟨M, h1, h2, h3, h4, h5, h6, h7⟩ :=
      exists_vertexModel_small_moebius h hs hsa e he hinj hev hrange hnc
    exact ⟨M, h1, h2, h3, h4, h5, h6,
      fun hc => absurd (hc (m (1, sr 0))) fun e' => absurd ((hev.2 0).symm.trans e') (by decide),
      Or.inr h7⟩

end LowDimensionalTopology.Refuter
