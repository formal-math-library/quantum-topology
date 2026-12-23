import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHornDual
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.VertexSets

/-!
# Extending maps over a face ending in an equivalence

A map on a union of faces into a quasicategory extends over one more face, if with it exactly the
face and its facet opposite to the last vertex are new and the last edge of the face is an
equivalence wherever it is given. The last edge then is an equivalence.

## Main results

* `SSet.exists_extension_insertFace_last`
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace SSet

open stdSimplex

variable {S : SSet.{u}} [Quasicategory S] {n : ℕ}

/-- A simplex of a standard simplex with the given two vertices. -/
def IsEdgeBetween (y : (Δ[n] : SSet.{u}) _⦋1⦌) (a b : Fin (n + 1)) : Prop :=
  asOrderHom y 0 = a ∧ asOrderHom y 1 = b

/-- A map on a union of faces extends over one more face when this adds exactly that face and its
facet opposite to the last vertex and the last edge is an equivalence where given. -/
theorem exists_extension_insertFace_last (𝓕 : LowerSet (Finset (Fin (n + 1))))
    (T : Finset (Fin (n + 1))) {a b : Fin (n + 1)} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hpred : ∀ i ∈ T, i = b ∨ i ≤ a) (hT : T.erase b ∉ 𝓕)
    (hA : ∀ i ∈ T, i ≠ b → T.erase i ∈ 𝓕)
    (φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ S)
    (hedge : ∀ (y : (ofVertices.{u} 𝓕 : SSet.{u}) _⦋1⦌), IsEdgeBetween y.1 a b →
      IsEquivalenceEdge_o (Edge.mk' (φ.app _ y))) :
    ∃ ψ : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}) ⟶ S,
      Subcomplex.homOfLE (ofVertices_mono le_sup_left) ≫ ψ = φ ∧
        ∀ (y : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}) _⦋1⦌), IsEdgeBetween y.1 a b →
          IsEquivalenceEdge_o (Edge.mk' (ψ.app _ y)) := by
  obtain ⟨d, hd⟩ : ∃ d, T.card = d + 2 := ⟨T.card - 2, by
    have := Finset.one_lt_card.2 ⟨a, ha, b, hb, hab.ne⟩
    omega⟩
  let e := T.orderEmbOfFin hd
  have he : Finset.univ.image e = T := Finset.image_orderEmbOfFin_univ T hd
  have hmem : ∀ i ∈ T, ∃ i', e i' = i := fun i hi ↦ by
    rw [← he] at hi
    simpa using hi
  have hlast : e (Fin.last (d + 1)) = b := by
    obtain ⟨b', rfl⟩ := hmem b hb
    refine le_antisymm ?_ (e.monotone (Fin.le_last b'))
    rcases hpred _ (T.orderEmbOfFin_mem hd (Fin.last (d + 1))) with h | h
    exacts [h.le, h.trans hab.le]
  have hprev : e (Fin.last d).castSucc = a := by
    obtain ⟨a', rfl⟩ := hmem a ha
    refine le_antisymm ?_ (e.monotone ?_)
    · rcases hpred _ (T.orderEmbOfFin_mem hd (Fin.last d).castSucc) with h | h
      · exact absurd (e.injective (h.trans hlast.symm)) (by simp [Fin.ext_iff])
      · exact h
    · have h' : (a' : ℕ) < d + 1 := Fin.lt_def.1 (e.lt_iff_lt.1 (hlast.symm ▸ hab))
      exact Fin.le_def.2 (Nat.le_of_lt_succ h')
  rw [← hlast] at hT hA
  let g : (Δ[d + 1] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.Hom.mk e.toOrderHom)
  obtain ⟨ψ, hψ, -, τ, hτ, hψg⟩ := exists_lift_attachFace (F := terminal.from S) 𝓕 T e he
    (Fin.last (d + 1)) hT hA φ (terminal.from _) (Subsingleton.elim _ _)
    (fun τ ↦ d = 0 → ∃ x, τ = SSet.const x) fun σ hσ _ ↦ by
      suffices ∃ τ : (Δ[d + 1] : SSet.{u}) ⟶ S, (Λ[d + 1, Fin.last (d + 1)] :
          (Δ[d + 1] : SSet.{u}).Subcomplex).ι ≫ τ = σ ∧ (d = 0 → ∃ x, τ = SSet.const x) from
        this.imp fun τ hτ ↦ ⟨hτ.1, Subsingleton.elim _ _, hτ.2⟩
      rcases d with _ | d
      · have hone : ∀ {m} (y : (Λ[1, Fin.last 1] : SSet.{u}).obj m) (i), asOrderHom y.1 i = 1 :=
          fun {m} y i ↦ by
            obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range y.1 _).1 y.2
            obtain rfl : j = 0 := (Fin.exists_fin_two.1 ⟨j, rfl⟩).resolve_right fun h ↦ hj h
            exact (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h ↦ hj' ⟨i, h⟩
        let v : (Λ[1, Fin.last 1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm 1, by
          rw [mem_horn_iff_notMem_range]
          refine ⟨0, (Fin.last_pos').ne, ?_⟩
          rintro ⟨i, hi⟩
          fin_cases i
          exact absurd hi Fin.zero_ne_one.symm⟩
        refine ⟨SSet.const (σ.app _ v), NatTrans.ext (funext fun m ↦
          ConcreteCategory.hom_ext _ _ fun y ↦ ?_), fun _ ↦ ⟨_, rfl⟩⟩
        refine (NatTrans.naturality_apply σ (SimplexCategory.const m.unop ⦋0⦌ 0).op v).symm.trans
          (congrArg (σ.app m) (Subtype.ext ?_))
        exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun i ↦ (hone y i).symm)))
      · let y : (Δ[d + 2] : SSet.{u}) _⦋1⦌ := stdSimplex.edge (d + 2) (Fin.last (d + 1)).castSucc
          (Fin.last (d + 2)) (Fin.le_last _)
        have hy : y ∈ (Λ[d + 2, Fin.last (d + 2)] : (Δ[d + 2] : SSet.{u}).Subcomplex).obj _ := by
          rw [mem_horn_iff_notMem_range]
          refine ⟨0, (Fin.last_pos').ne, ?_⟩
          rintro ⟨i, hi⟩
          fin_cases i
          · have := congrArg Fin.val hi
            change d + 1 = 0 at this
            omega
          · have := congrArg Fin.val hi
            change d + 2 = 0 at this
            omega
        have hy' : g.app _ y ∈ (ofVertices.{u} 𝓕).obj _ := by
          refine 𝓕.lower (fun i hi ↦ ?_) (hA (e 0) (T.orderEmbOfFin_mem hd 0)
            fun h ↦ by simpa [Fin.ext_iff] using e.injective h)
          rw [vertices_map] at hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
          refine Finset.mem_erase.2 ⟨fun h ↦ ?_, T.orderEmbOfFin_mem hd j⟩
          obtain rfl : j = 0 := e.injective h
          obtain ⟨i, hi⟩ := mem_vertices.1 hj
          have := congrArg Fin.val hi
          fin_cases i
          · change d + 1 = 0 at this
            omega
          · change d + 2 = 0 at this
            omega
        obtain ⟨τ, hτ⟩ := exists_filler_horn_last_of_isEquivalenceEdge σ ⟨y, hy⟩ rfl rfl (by
          rw [hσ _ ⟨y, hy⟩ hy']
          exact hedge _ ⟨hprev, hlast⟩)
        exact ⟨τ, hτ, fun h ↦ absurd h (Nat.succ_ne_zero d)⟩
  refine ⟨ψ, hψ, fun ⟨y, hy⟩ hyab ↦ ?_⟩
  by_cases hy𝓕 : y ∈ (ofVertices.{u} 𝓕).obj _
  · exact isEquivalenceEdge_of_edge_eq (ConcreteCategory.congr_hom
      (NatTrans.congr_app hψ (op ⦋1⦌)) ⟨y, hy𝓕⟩).symm (hedge ⟨y, hy𝓕⟩ hyab)
  have hvert : vertices y ⊆ {a, b} := fun i hi ↦ by
    obtain ⟨j, rfl⟩ := mem_vertices.1 hi
    fin_cases j <;> simp [hyab.1, hyab.2]
  have hd0 : d = 0 := by
    by_contra hd0
    have h0 : e 0 ≠ a := fun h ↦ by
      have := congrArg Fin.val (e.injective (h.trans hprev.symm))
      simp at this
      omega
    have h0' : e 0 ≠ b := fun h ↦ by
      simpa using congrArg Fin.val (e.injective (h.trans hlast.symm))
    refine hy𝓕 (𝓕.lower (fun i hi ↦ ?_)
      (hA (e 0) (T.orderEmbOfFin_mem hd 0) fun h ↦ h0' (h.trans hlast)))
    rcases Finset.mem_insert.1 (hvert hi) with rfl | h
    · exact Finset.mem_erase.2 ⟨h0.symm, ha⟩
    · obtain rfl := Finset.mem_singleton.1 h
      exact Finset.mem_erase.2 ⟨h0'.symm, hb⟩
  subst hd0
  obtain ⟨x, rfl⟩ := hτ rfl
  let z : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hyz : g.app _ z = y := by
    ext i : 1
    fin_cases i
    exacts [hprev.trans hyab.1.symm, hlast.trans hyab.2.symm]
  subst hyz
  refine isEquivalenceEdge_of_edge_eq (e := Edge.id x) ?_ ⟨Edge.InvStruct.invStructId _⟩
  refine Eq.trans ?_ (hψg (op ⦋1⦌) z hy).symm
  exact congrArg (fun f ↦ S.map f x) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ _))

end SSet
