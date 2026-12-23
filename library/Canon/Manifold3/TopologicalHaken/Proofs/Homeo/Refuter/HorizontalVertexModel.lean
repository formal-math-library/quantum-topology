/-
Models of the horizontal vertices of an action on a tree.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Presentation
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.HorizontalStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Models of horizontal vertices

Let the stabiliser of a vertex be the group of a horizontal vertex over a large base, with the
ends at the circles fixing one neighbour in each orbit.  Then the listed presentation of the
horizontal group gives a model of the vertex with all ends glued, the rotation as fibre and the
reflections of the model as mirrors, and the model is a standard rigid vertex.

## Main results

* `LowDimensionalTopology.Refuter.exists_vertexModel_horizontal`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.SeifertBordered MulAction
open LowDimensionalTopology.Splitting DihedralGroup

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {x : X} {ε : Bool} {g n : ℕ}

/-- **A horizontal group in a stabiliser gives a model of the vertex.** -/
theorem exists_vertexModel_horizontal (hL : IsLarge ε g n (Fin.elim0 : Fin 0 → ℕ))
    (e : HorizontalGroup ε g n ≃* stabilizer O x) (hpar : ∀ a, χ (e a : O) = horizontalParity a)
    (y : Fin n → X) (hadj : ∀ j, T.Adj x (y j))
    (hrange : ∀ j a, a ∈ (horizontalEnd j).range ↔ (e a : O) • y j = y j)
    (hinj : ∀ j j' a, (e a : O) • y j = y j' → j = j')
    (hcover : ∀ z, T.Adj x z → ∃ j a, (e a : O) • y j = z) :
    ∃ M : VertexModel T χ x, M.presentation = horizontalPresentation ε g n ∧
      M.glued = List.range n ∧ (∀ j : Fin n, M.edge j = y j) ∧
      IsHorizontalVertex M.vertex ε g n (List.range n) (List.range (numMirrors ε))
        (M.equiv.trans e.symm) ∧
      ∀ small : Prop, ¬small → IsStandardVertex { M.vertex with ends := M.glued } small := by
  classical
  obtain ⟨f, -⟩ := exists_presentationEquiv ε g n
  let mk : ℕ → MarkedEnd (listedGroup (horizontalPresentation ε g n)) := fun i =>
    if h : i < n then .inr (f.symm.toMonoidHom.comp (horizontalEnd ⟨i, h⟩)) else .inl 1
  have hmk : ∀ j : Fin n, mk j = .inr (f.symm.toMonoidHom.comp (horizontalEnd j)) := fun j =>
    dif_pos j.2
  let φ := f.trans e
  have hval : ∀ a, (φ (f.symm a) : O) = e a := fun a => by
    show ((e (f (f.symm a)) : stabilizer O x) : O) = e a
    rw [f.apply_symm_apply]
  let V : MarkedVertex (listedGroup (horizontalPresentation ε g n)) :=
    { parity := χ.comp ((stabilizer O x).subtype.comp φ.toMonoidHom)
      mark := mk
      ends := List.range n
      mirror := fun k => f.symm (horizontalMirror k)
      mirrors := List.range (numMirrors ε)
      fibre := f.symm horizontalFibre }
  have hV : IsHorizontalVertex V ε g n (List.range n) (List.range (numMirrors ε)) f :=
    { large := hL
      parity := fun a => hpar (f a)
      fibre := f.apply_symm_apply _
      ends := rfl
      length_ends := List.length_range
      nodup_ends := List.nodup_range
      mark := fun j => by
        refine ⟨f.symm.toMonoidHom.comp (horizontalEnd j), 1, ?_, fun v => by simp⟩
        show mk _ = _
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range, hmk]
      mirrors := rfl
      length_mirrors := List.length_range
      nodup_mirrors := List.nodup_range
      mirror := fun k hk => by
        show IsConj (f (f.symm (horizontalMirror _))) _
        rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range, f.apply_symm_apply] }
  have hlt : ∀ i ∈ List.range n, ∃ j : Fin n, (j : ℕ) = i := fun i hi =>
    ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  let ed : ℕ → X := fun i => if h : i < n then y ⟨i, h⟩ else x
  have hed : ∀ j : Fin n, ed j = y j := fun j => dif_pos j.2
  let M : VertexModel T χ x :=
    { presentation := horizontalPresentation ε g n
      equiv := φ
      vertex := V
      glued := List.range n
      edge := ed
      glued_subset := fun _ hi => hi
      nodup := List.nodup_range
      parity_eq := fun _ => rfl
      injective := fun i hi => by
        obtain ⟨j, rfl⟩ := hlt i hi
        show (mk j).Injective
        rw [hmk]
        exact f.symm.injective.comp (injective_horizontalEnd hL j)
      adj := fun i hi => by
        obtain ⟨j, rfl⟩ := hlt i hi
        rw [hed]
        exact hadj j
      range_iff := fun i hi a => by
        obtain ⟨j, rfl⟩ := hlt i hi
        obtain ⟨b, rfl⟩ := f.symm.surjective a
        show f.symm b ∈ (mk j).range ↔ _
        rw [hmk, hed, hval, ← hrange]
        exact ⟨fun ⟨v, hv⟩ => ⟨v, f.symm.injective hv⟩, fun ⟨v, hv⟩ => ⟨v, congrArg f.symm hv⟩⟩
      orbit_inj := fun i hi i' hi' a ha => by
        obtain ⟨j, rfl⟩ := hlt i hi
        obtain ⟨j', rfl⟩ := hlt i' hi'
        obtain ⟨b, rfl⟩ := f.symm.surjective a
        rw [hed, hed, hval] at ha
        rw [hinj j j' b ha]
      orbit_cover := fun z hz => by
        obtain ⟨j, a, ha⟩ := hcover z hz
        exact ⟨j, List.mem_range.2 j.2, f.symm a, by rw [hed, hval, ha]⟩
      fibre_coord := fun _ i hi => by
        obtain ⟨j, rfl⟩ := hlt i hi
        refine ⟨(0, 1), ?_⟩
        show coordVal (mk j) (0, 1) = f.symm horizontalFibre
        rw [hmk]
        refine congrArg f.symm (SemidirectProduct.ext ?_ ?_)
        · exact (horizontalEnd_left j _).trans rfl
        · exact (horizontalEnd_right j _).trans (zpow_zero _) }
  refine ⟨M, rfl, rfl, hed, ?_, fun small hs => isStandardVertex_horizontal hV hs fun _ h => h⟩
  rw [show M.equiv.trans e.symm = f from MulEquiv.ext fun a => e.symm_apply_apply (f a)]
  exact hV

end LowDimensionalTopology.Refuter

end
