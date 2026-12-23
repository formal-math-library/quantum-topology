/-
The cube of the marked spaces of the states of a diagram.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.DiagramExists.ClosedWord
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.StateLayers
import Canon.Lemmas.Khovanov.MarkedGrading

/-!
# The cube of the layers of the states

The words of two neighbouring states differ in the layer of one crossing.  On the values of the
words at a model the operators of the ends give marked bases in the quantum degrees, and a map
along an edge that kills
only what the sum of the operators at the crossing kills, or reaches all that it reaches, is not
zero.

## Main results

* `KernelCalculus.CautisKamnitzer.StateLayers.exists_marked_cube`
-/

open CategoryTheory

namespace KernelCalculus.CautisKamnitzer.StateLayers

open _root_.CautisKamnitzer _root_.CautisKamnitzer.StateLayers

open Diagram Diagram.Layered Diagram.Sliced FoamCat FlatResolution

open Function (update)

/-- The crossings of the code of a diagram are those of its layers. -/
theorem numCrossings_toPD (D : TangleDiagram [] []) :
    (toPD D.toSliced).numCrossings = crossings D.1 := by
  rw [toPD_eq_wordPD (show IsSliced D.toSliced 0 0 from isSliced_map_layerRow D.2)]
  show (dartEnds D.toSliced).length / 4 = _
  rw [length_dartEnds, Nat.mul_div_cancel_left _ (by norm_num : 0 < 4), TangleDiagram.toSliced,
    List.map_reverse, List.sum_reverse, sum_countP_layerRow]

/-- The layers of a state only see the numbers of their crossings. -/
theorem stateWord_congr : ∀ (ls : List TangleLayer) {σ τ : ℕ → Bool},
    (∀ n < crossings ls, σ n = τ n) → stateWord ls σ = stateWord ls τ
  | [], _, _, _ => rfl
  | ((p, piece, q) :: ls), σ, τ, h => by
    have hls : crossings ls ≤ crossings ((p, piece, q) :: ls) := by
      simp [crossings, List.countP_cons]
    simp only [stateWord]
    rw [stateWord_congr ls fun n hn => h n (hn.trans_le hls)]
    obtain f | x | x | ⟨x, y, over⟩ := piece
    · exact f.elim
    · rfl
    · rfl
    · rw [h _ (by simp [crossings])]

variable {D : TangleDiagram [] []}

/-- The points next to the layer of a crossing in the word of a state are ends. -/
theorem exists_end_next_to_crossing {σ : ℕ → Bool} {A B : List LayerStep} {k i t a : ℕ}
    {b : Bool × Bool} (hW : stateWord D.1 σ = A ++ .inr (b, i) :: B)
    (hA : lastRow afterLayer A 0 = k)
    (ht : t = B.length ∨ t = B.length + 1) (ha : a < i + 2) :
    ∃ g, IsEnd D.toSliced g ∧ (D.1.length - (linePoint g).1, (linePoint g).2) = (t, a) := by
  have hpath : IsLayerPath (stateWord D.1 σ) 0 := by
    simpa using isLayerPath_stateWord σ D.2 [] rfl
  rw [hW] at hpath
  have hk : i + 2 ≤ k := hA ▸ (isLayerPath_drop hpath).1
  refine exists_end_of_place (σ := σ) ?_
  rw [hW]
  rcases ht with rfl | rfl
  · refine ⟨A ++ [.inr (b, i)], B, by simp, rfl, ?_⟩
    show a < lastRow afterLayer (A ++ [.inr (b, i)]) 0
    rw [lastRow_append]
    exact lt_of_lt_of_le ha (hA.symm ▸ hk)
  · exact ⟨A, .inr (b, i) :: B, rfl, by simp, lt_of_lt_of_le ha (hA.symm ▸ hk)⟩

universe w v v' u

variable {K : Type w} [Field K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {F : LayerFunctors.{w, v, v'} K C} {Base : C 0 → Prop}

/-- The value of the layers of a state at an object. -/
@[reducible] def stateSpace (F : LayerFunctors.{w, v, v'} K C) (D : TangleDiagram [] []) (X : C 0)
    (st : (toPD D.toSliced).State) : ModuleCat.{v'} K :=
  (F.along (stateWord D.1 (stateBit st)) 0).obj X

/-- **The marked spaces of the states and the maps along the edges.**  If the values are graded
with the dimensions of the quantum degrees and the operators lower the degree by two, there are
operators of the arcs and bases of labellings in these degrees on which they act as markings; a map
that commutes with the operators of the ends commutes with those of the arcs, and one along an edge
that kills only what the sum of two operators of ends kills, or reaches all that it reaches, is not
zero. -/
theorem exists_marked_cube [CharZero K] (hc : F.IsCompatible) (hM : F.HasModels Base)
    (hR : HasRelations F Base) {X : C 0} (hX : F.IsModel Base 0 X)
    (P : ∀ st : (toPD D.toSliced).State, ℤ → Submodule K (stateSpace F D X st))
    (hP : ∀ st, iSupIndep (P st)) (htop : ∀ st, iSup (P st) = ⊤)
    (hfin : ∀ st q, Module.Finite K (P st q))
    (hrank : ∀ st q, Module.finrank K (P st q) = Fintype.card {ℓ : (toPD D.toSliced).Circle st →
      Bool // (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree = q})
    (hdeg : ∀ st g, IsEnd D.toSliced g → ∀ q, ∀ u ∈ P st q,
      endDot F D (stateBit st) X (linePoint g) u ∈ P st (q - 2))
    (hdim : ∀ st : (toPD D.toSliced).State, Module.finrank K (stateSpace F D X st) =
      2 ^ Fintype.card ((toPD D.toSliced).Circle st)) :
    ∃ (y : ∀ st, (toPD D.toSliced).Edge → Module.End K (stateSpace F D X st))
      (b : ∀ st, Module.Basis ((toPD D.toSliced).Circle st → Bool) K (stateSpace F D X st)),
      (∀ st, KhovanovB.CubeCommutes.ActsByMarking ((toPD D.toSliced).circleOf st) (y st) (b st)) ∧
      (∀ st ℓ, b st ℓ ∈ P st (⟨st, ℓ⟩ : KhovanovB.EnhancedState (toPD D.toSliced)).qDegree) ∧
      (∀ st st' (T : stateSpace F D X st →ₗ[K] stateSpace F D X st'),
        (∀ g, IsEnd D.toSliced g → ∀ v, T (endDot F D (stateBit st) X (linePoint g) v) =
          endDot F D (stateBit st') X (linePoint g) (T v)) →
        ∀ e v, T (y st e v) = y st' e (T v)) ∧
      ∀ st st' (T : stateSpace F D X st →ₗ[K] stateSpace F D X st') g g',
        IsEnd D.toSliced g → IsEnd D.toSliced g' →
        (LinearMap.ker T ≤ LinearMap.ker (endDot F D (stateBit st) X (linePoint g) +
            endDot F D (stateBit st) X (linePoint g')) ∨
          LinearMap.range (endDot F D (stateBit st') X (linePoint g) +
            endDot F D (stateBit st') X (linePoint g')) ≤ LinearMap.range T) → T ≠ 0 := by
  classical
  have hw : IsSliced D.toSliced 0 0 := isSliced_map_layerRow D.2
  choose ge hge hside harc using fun e => exists_end_of_edge (D := toPD D.toSliced) hw rfl e
  choose b₀ hb₀ using fun st =>
    StateLayers.exists_marked_basis hc hM hR hX st (fun e => linePoint (ge e))
    (fun e => ⟨ge e, hge e, harc e, rfl⟩) (hdim st)
  choose b hb hbdeg using fun st =>
    KhovanovB.exists_labelling_basis_mem_qDegree st
      (fun e => endDot F D (stateBit st) X (linePoint (ge e)))
      (fun e => (b₀ st).ext fun ℓ => by
        rw [Module.End.mul_apply, hb₀ st e ℓ, LinearMap.zero_apply]
        split_ifs with h
        · exact map_zero _
        · rw [hb₀ st e]; simp)
      (fun e e' => (b₀ st).ext fun ℓ => by
        by_cases h : (toPD D.toSliced).circleOf st e = (toPD D.toSliced).circleOf st e'
        · simp only [Module.End.mul_apply, hb₀ st e, hb₀ st e', h]
          split_ifs <;> simp [hb₀ st e, hb₀ st e', *]
        · simp only [Module.End.mul_apply, hb₀ st e ℓ, hb₀ st e' ℓ]
          split_ifs <;>
            simp [hb₀ st e, hb₀ st e', Ne.symm h, *, Function.update_comm h])
      (fun e e' h => (b₀ st).ext fun ℓ => by rw [hb₀ st e ℓ, hb₀ st e' ℓ, h])
      (b₀ st fun _ => false) (fun S hS hcl => top_unique <| (b₀ st).span_eq ▸ Submodule.span_le.2
        (Set.range_subset_iff.2 fun ℓ => KhovanovB.CubeCommutes.labelling_mem
          ((toPD D.toSliced).circleOf_surjective st) (hb₀ st) (fun _ : Unit => S) () () hS
          (fun e _ u hu => hcl e u hu) ℓ))
      (P st) (hP st) (htop st) (hfin st) (hrank st) fun e => hdeg st _ (hge e)
  have hy : ∀ g, IsEnd D.toSliced g → ∀ st, ∃ e, endDot F D (stateBit st) X (linePoint g) =
      endDot F D (stateBit st) X (linePoint (ge e)) := fun g hg st => by
    obtain ⟨e, he⟩ := exists_isArcAt hw rfl hg
    exact ⟨e, he.eq_of_constant hw rfl (isConstantAlong_endDot hc hM hR hX _) hg (hge e)
      (harc e) rfl⟩
  refine ⟨fun st e => endDot F D (stateBit st) X (linePoint (ge e)), b, hb,
    hbdeg, fun st st' T hT e v => hT _ (hge e) v, ?_⟩
  rintro st st' T g g' hg hg' (h | h) rfl
  · obtain ⟨e, he⟩ := hy g hg st
    obtain ⟨e', he'⟩ := hy g' hg' st
    rw [LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top, he, he'] at h
    exact (hb st).add_ne_zero e e' h
  · obtain ⟨e, he⟩ := hy g hg st'
    obtain ⟨e', he'⟩ := hy g' hg' st'
    rw [LinearMap.range_zero, le_bot_iff, LinearMap.range_eq_bot, he, he'] at h
    exact (hb st').add_ne_zero e e' h

end KernelCalculus.CautisKamnitzer.StateLayers
