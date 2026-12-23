/-
The two erasures of a slide after the chains at all paths.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidTransfer

/-!
# The two erasures of a slide on subdivided paths

Two edges of a decomposition are subdivided, by the vertices `lL` and `lQ`, and further vertices
`lr` of valency two are listed.  Erasing the vertices of one path and then its edge may be
followed by the erasure of all other listed vertices.  Both composites factor through the chain at
all listed vertices: on the decomposition that it leaves one edge is erased.

## Main definitions

* `SlideSquare`: the common factor of the two composites.

## Main results

* `exists_slideSquare`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F D₀ V₀ E₀ F₀ D₂ V₂ E₂ F₂ Dn₀ Vn₀ En₀ Fn₀ Dn₂ Vn₂ En₂ Fn₂ : Type t}
  [Finite D] [Finite D₀] [Finite D₂] [Finite Dn₀] [Finite Dn₂]
  {M : CombinatorialMapB D V E F} {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {N₀ : CombinatorialMapB Dn₀ Vn₀ En₀ Fn₀}
  {N₂ : CombinatorialMapB Dn₂ Vn₂ En₂ Fn₂}
  {o : Orientation M} {o₀ : Orientation M₀} {o₂ : Orientation M₂} {p₀ : Orientation N₀}
  {p₂ : Orientation N₂} {base : F → D} {b₀ : F₀ → D₀} {b₂ bB : F₂ → D₂} {a₀ : Fn₀ → Dn₀}
  {a₂ : Fn₂ → Dn₂} {Z : F → Option (Center C)} {Z₀ : F₀ → Option (Center C)}
  {Z₂ : F₂ → Option (Center C)} {W₀ : Fn₀ → Option (Center C)} {W₂ : Fn₂ → Option (Center C)}
  {ι₀ : D₀ → D} {ι₂ : D₂ → D} {κ₀ : Dn₀ → D₀} {κ₂ : Dn₂ → D₂} {d₀ : D₀} {d₂ : D₂}
  {lL lQ lr : List D}
  {T₀ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₀ o₀ b₀ Z₀}
  {T₂ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₂ o₂ b₂ Z₂}

open Classical in
/-- The composite of two erasures of paths and edges through the chain at all listed vertices:
on the decomposition that this chain leaves, one edge is erased. -/
structure SlideSquare (o : Orientation M) (base : F → D) (Z : F → Option (Center C))
    (lL lQ lr : List D) (ι₀ : D₀ → D) (ι₂ : D₂ → D) (d₀ : D₀) (d₂ : D₂)
    (T₀ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₀ o₀ b₀ Z₀)
    (T₂ : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M₂ o₂ b₂ Z₂)
    (hc₀ : EraseCompatible M₀ N₀ κ₀ d₀ o₀ p₀ b₀ a₀)
    (hn₀ : W₀ (hc₀.1.faceMap (M₀.face d₀)) = none) (hW₀ : ∀ f, W₀ (hc₀.1.faceMap f) = Z₀ f)
    (hB : ∀ f, M₂.face (b₂ f) = M₂.face (bB f)) (hBY : ∀ f, Z₂ f ≠ none → b₂ f = bB f)
    (hc₂ : EraseCompatible M₂ N₂ κ₂ d₂ o₂ p₂ bB a₂)
    (hn₂ : W₂ (hc₂.1.faceMap (M₂.face d₂)) = none) (hW₂ : ∀ f, W₂ (hc₂.1.faceMap f) = Z₂ f) where
  /-- The darts after the chain. -/
  Dart : Type t
  /-- The vertices after the chain. -/
  Vertex : Type t
  /-- The edges after the chain. -/
  Edge : Type t
  /-- The cells after the chain. -/
  Cell : Type t
  [finite : Finite Dart]
  /-- The decomposition after the chain. -/
  map : CombinatorialMapB Dart Vertex Edge Cell
  orientation : Orientation map
  base' : Cell → Dart
  baseEnds : Cell → Dart
  face_ends : ∀ f, map.face (base' f) = map.face (baseEnds f)
  colour : Cell → Option (Center C)
  ends_disc : ∀ f, colour f ≠ none → base' f = baseEnds f
  dartBelow : Dart → D
  chainMap : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C map orientation base' colour
  left : Dart
  right : Dart
  /-- The darts without the first edge. -/
  Dart₀ : Type t
  /-- The vertices without the first edge. -/
  Vertex₀ : Type t
  /-- The edges without the first edge. -/
  Edge₀ : Type t
  /-- The cells without the first edge. -/
  Cell₀ : Type t
  [finite₀ : Finite Dart₀]
  map₀ : CombinatorialMapB Dart₀ Vertex₀ Edge₀ Cell₀
  orientation₀ : Orientation map₀
  base₀ : Cell₀ → Dart₀
  colour₀ : Cell₀ → Option (Center C)
  dartBelow₀ : Dart₀ → Dn₀
  dartAbove₀ : Dart₀ → Dart
  list₀ : List Dn₀
  chainMap₀ : extendedSpace k C N₀ p₀ a₀ W₀ →ₗ[k]
    extendedSpace k C map₀ orientation₀ base₀ colour₀
  compatible₀ : EraseCompatible map map₀ dartAbove₀ (map.flip left) orientation orientation₀
    base' base₀
  ordinary₀ : colour₀ (compatible₀.1.faceMap (map.face (map.flip left))) = none
  colour_eq₀ : ∀ f, colour₀ (compatible₀.1.faceMap f) = colour f
  /-- The darts without the second edge. -/
  Dart₂ : Type t
  /-- The vertices without the second edge. -/
  Vertex₂ : Type t
  /-- The edges without the second edge. -/
  Edge₂ : Type t
  /-- The cells without the second edge. -/
  Cell₂ : Type t
  [finite₂ : Finite Dart₂]
  map₂ : CombinatorialMapB Dart₂ Vertex₂ Edge₂ Cell₂
  orientation₂ : Orientation map₂
  base₂ : Cell₂ → Dart₂
  colour₂ : Cell₂ → Option (Center C)
  dartBelow₂ : Dart₂ → Dn₂
  dartAbove₂ : Dart₂ → Dart
  list₂ : List Dn₂
  chainMap₂ : extendedSpace k C N₂ p₂ a₂ W₂ →ₗ[k]
    extendedSpace k C map₂ orientation₂ base₂ colour₂
  compatible₂ : EraseCompatible map map₂ dartAbove₂ right orientation orientation₂ baseEnds base₂
  ordinary₂ : colour₂ (compatible₂.1.faceMap (map.face right)) = none
  colour_eq₂ : ∀ f, colour₂ (compatible₂.1.faceMap f) = colour f
  injective : Function.Injective dartBelow
  flip_left_eq : dartBelow (map.flip left) = ι₀ d₀
  left_eq : dartBelow left = ι₀ (M₀.flip d₀)
  right_eq : dartBelow right = ι₂ d₂
  flip_right_eq : dartBelow (map.flip right) = ι₂ (M₂.flip d₂)
  map_walk : ∀ x, (walk map x).map dartBelow = (walk M (dartBelow x)).filter fun y =>
    decide (∀ v ∈ lL ++ lQ ++ lr, y ≠ v ∧ y ≠ M.rot v)
  ends_off : ∀ f, f ≠ map.face right → f ≠ map.face (map.flip right) → base' f = baseEnds f
  chain₀ : VertexChain k N₀ p₀ a₀ W₀ map₀ orientation₀ base₀ colour₀ dartBelow₀ list₀ chainMap₀
  list_eq₀ : list₀.map (ι₀ ∘ κ₀) = lQ ++ lr
  dart_eq₀ : ∀ x, ι₀ (κ₀ (dartBelow₀ x)) = dartBelow (dartAbove₀ x)
  chain₂ : VertexChain k N₂ p₂ a₂ W₂ map₂ orientation₂ base₂ colour₂ dartBelow₂ list₂ chainMap₂
  list_eq₂ : list₂.map (ι₂ ∘ κ₂) = lL ++ lr
  dart_eq₂ : ∀ x, ι₂ (κ₂ (dartBelow₂ x)) = dartBelow (dartAbove₂ x)
  square : ∀ x, chainMap₀ (extendedEraseEdgeNet k hc₀ hn₀
        (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW₀ f))) (T₀ x))) =
      extendedEraseEdgeNet k compatible₀ ordinary₀
        (extendedPrecomp (fun f => eqToHom (congrArg discSource (colour_eq₀ f))) (chainMap x)) ∧
    chainMap₂ (extendedEraseEdgeNet k hc₂ hn₂
        (extendedPrecomp (fun f => eqToHom (congrArg discSource (hW₂ f)))
          (extendedRebase k o₂ hB hBY (T₂ x)))) =
      extendedEraseEdgeNet k compatible₂ ordinary₂
        (extendedPrecomp (fun f => eqToHom (congrArg discSource (colour_eq₂ f)))
          (extendedRebase k orientation face_ends ends_disc (chainMap x)))

open Classical in
/-- **The two composites through the chain at all listed vertices.** -/
theorem exists_slideSquare (hb : ∀ f, M.face (base f) = f)
    (hbk : ∀ f, ∀ v ∈ lL ++ lQ ++ lr, base f ≠ v ∧ base f ≠ M.rot v)
    (hsep : ∀ v ∈ lQ, ∀ w ∈ lL, ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], x ≠ w ∧ x ≠ M.rot w)
    (hv : ∀ v ∈ lr, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ o.1 (M.rot v) = !o.1 v)
    (hnd : (lr.map M.vert).Nodup)
    (hdisj : ∀ v ∈ lr, ∀ w ∈ lL ++ lQ, v ≠ w ∧ v ≠ M.rot w)
    (hpath : ∀ (a : List D) (v : D) (b : List D), lr = a ++ v :: b →
      (∀ u ∈ lL ++ lQ ++ lr, M.flip v ≠ u ∧ M.flip v ≠ M.rot u) ∨ ∃ u ∈ a, M.flip v = M.rot u)
    (P₀ : VertexChain k M o base Z M₀ o₀ b₀ Z₀ ι₀ lL T₀)
    (hk₀ : ∀ x ∈ [ι₀ d₀, ι₀ (M₀.flip d₀)], ∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ M.rot v)
    (hc₀ : EraseCompatible M₀ N₀ κ₀ d₀ o₀ p₀ b₀ a₀)
    (hn₀ : W₀ (hc₀.1.faceMap (M₀.face d₀)) = none) (hW₀ : ∀ f, W₀ (hc₀.1.faceMap f) = Z₀ f)
    (P₂ : VertexChain k M o base Z M₂ o₂ b₂ Z₂ ι₂ lQ T₂)
    (hk₂ : ∀ x ∈ [ι₂ d₂, ι₂ (M₂.flip d₂)], ∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ M.rot v)
    (hB : ∀ f, M₂.face (b₂ f) = M₂.face (bB f)) (hBY : ∀ f, Z₂ f ≠ none → b₂ f = bB f)
    (hoff : ∀ f, f ≠ M₂.face d₂ → f ≠ M₂.face (M₂.flip d₂) → b₂ f = bB f)
    (hBk : ∀ f, ∀ v ∈ lL ++ lQ ++ lr, ι₂ (bB f) ≠ v ∧ ι₂ (bB f) ≠ M.rot v)
    (hc₂ : EraseCompatible M₂ N₂ κ₂ d₂ o₂ p₂ bB a₂)
    (hn₂ : W₂ (hc₂.1.faceMap (M₂.face d₂)) = none) (hW₂ : ∀ f, W₂ (hc₂.1.faceMap f) = Z₂ f) :
    Nonempty (SlideSquare o base Z lL lQ lr ι₀ ι₂ d₀ d₂ T₀ T₂ hc₀ hn₀ hW₀ hB hBY hc₂ hn₂ hW₂) := by
  have := Fintype.ofFinite D
  let Kept : D → Prop := fun x => ∀ v ∈ lL ++ lQ ++ lr, x ≠ v ∧ x ≠ M.rot v
  let S : List D := (Finset.univ.filter Kept).toList
  have hS : ∀ x, x ∈ S ↔ Kept x := fun x => by simp [S]
  have hla : ∀ v ∈ lQ, v ∈ Set.range ι₀ ∧ M.flip v ∈ Set.range ι₀ ∧
      M.flip (M.rot v) ∈ Set.range ι₀ := fun v hv' =>
    ⟨(P₀.mem_range_iff k _).2 fun w hw => hsep v hv' w hw _ (by simp),
      (P₀.mem_range_iff k _).2 fun w hw => hsep v hv' w hw _ (by simp),
      (P₀.mem_range_iff k _).2 fun w hw => hsep v hv' w hw _ (by simp)⟩
  -- the common decomposition
  obtain ⟨Dm, Vm, Em, Fm, _, M', o', b', Z', κa, κb, la', lb', A', B', PA, PB, hsq, hla', hlb',
    hAB⟩ := P₀.exists_chainSquare P₂ hla
  have PT := P₀.trans PA
  have hlist : lL ++ la'.map ι₀ = lL ++ lQ := by rw [hla']
  obtain ⟨Dk, Vk, Ek, Fk, _, K, s, g, U, ν, lr', R, PR, hlr'⟩ :=
    PT.exists_vertexChain_rest hb (S := S) (fun f => (hS _).2 (hbk f)) (lr := lr)
      (fun x hx v hv' => (hS x).1 hx v (by rwa [hlist] at hv'))
      hv hnd (fun v hv' => (PT.mem_range_iff k v).2 fun w hw => hdisj v hv' w
        (by rwa [hlist] at hw))
      fun a v b e => (hpath a v b e).imp_left fun h => (hS _).2 h
  have PG := PT.trans PR
  have hlist' : (lL ++ la'.map ι₀) ++ lr'.map (ι₀ ∘ κa) = lL ++ lQ ++ lr := by rw [hla', hlr']
  have hrange : ∀ x, x ∈ Set.range (ι₀ ∘ κa ∘ ν) ↔ Kept x := fun x => by
    rw [← Function.comp_assoc, PG.mem_range_iff k, hlist']
  have hinj₀ := VertexChain.injective k P₀
  have hinj₂ := VertexChain.injective k P₂
  have hinjK := VertexChain.injective k PG
  have hsq' : ∀ x, ι₂ (κb (ν x)) = ι₀ (κa (ν x)) := fun x => (hsq (ν x)).symm
  have hmem : ∀ y ∈ [ι₀ d₀, ι₀ (M₀.flip d₀), ι₂ d₂, ι₂ (M₂.flip d₂)],
      ∃ z, ι₀ (κa (ν z)) = y := fun y hy => (hrange y).2 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    exacts [hk₀ _ (by simp), hk₀ _ (by simp), hk₂ _ (by simp), hk₂ _ (by simp)])
  -- the side of the first path
  obtain ⟨L', hL'⟩ := hmem (ι₀ d₀) (by simp)
  obtain ⟨L, hL⟩ := hmem (ι₀ (M₀.flip d₀)) (by simp)
  obtain ⟨R₀, X₀, Y₀, J₀, _, K₀, s₀, g₀, U₀, μ₀, j₀, d₀', m₀, A₀, hj₀, hjn₀, hU₀, hA₀, hμ₀,
      hd₀', hm₀, heq₀⟩ := (PA.trans PR).exists_edgeSquare hc₀ hn₀ hW₀ ⟨L', hinj₀ hL'⟩
        ⟨L, hinj₀ hL⟩
  obtain rfl : d₀' = K.flip L := by
    have e : K.flip d₀' = L := (PA.trans PR).injective k <| hinj₀ <| by
      refine Eq.trans ?_ hL.symm
      refine congrArg ι₀ (((PA.trans PR).flip_apply_of_mem k ?_).trans (congrArg M₀.flip hd₀'))
      rw [hd₀']
      exact ⟨L, hinj₀ hL⟩
    rw [← e, K.flip_flip]
  -- the side of the second path
  obtain ⟨Q, hQ⟩ := hmem (ι₂ d₂) (by simp)
  obtain ⟨Q', hQ'⟩ := hmem (ι₂ (M₂.flip d₂)) (by simp)
  have PBR := PB.trans PR
  have hk : ∀ f, bB f ∈ Set.range (κb ∘ ν) := fun f => by
    obtain ⟨z, hz⟩ := (hrange _).2 (hBk f)
    exact ⟨z, hinj₂ ((hsq' z).trans hz)⟩
  obtain ⟨gB, T', hgB, hgY, Q'', hQ''⟩ :=
    PBR.exists_rebase (fun f => (hB f).symm.trans (P₂.face_base' k hb f)) hB hBY hk
  obtain ⟨R₂, X₂, Y₂, J₂, _, K₂, s₂, g₂, U₂, μ₂, j₂, d₂', m₂, A₂, hj₂, hjn₂, hU₂, hA₂, hμ₂,
      hd₂', hm₂, heq₂⟩ := Q''.exists_edgeSquare hc₂ hn₂ hW₂
        ⟨Q, hinj₂ ((hsq' Q).trans hQ)⟩ ⟨Q', hinj₂ ((hsq' Q').trans hQ')⟩
  obtain rfl : Q = d₂' := hinjK
    (hQ.trans ((congrArg ι₂ hd₂').symm.trans (hsq' d₂')))
  have hfQ : ι₂ (κb (ν (K.flip Q))) = ι₂ (M₂.flip d₂) := by
    refine congrArg ι₂ ((PBR.flip_apply_of_mem k ?_).trans (congrArg M₂.flip hd₂'))
    rw [hd₂']
    exact ⟨Q', hinj₂ ((hsq' Q').trans hQ')⟩
  have hoffK : ∀ f, f ≠ K.face Q → f ≠ K.face (K.flip Q) → g f = gB f := fun f hf hf' => by
    have e₁ := PBR.base_eq k (P₂.face_base' k hb) f
    have e₂ := Q''.base_eq k (fun f => (hB f).symm.trans (P₂.face_base' k hb f)) f
    have hff : M₂.face (κb (ν (g f))) = M₂.face (κb (ν (gB f))) :=
      (PBR.face_eq_iff k _ _).1 (hgB f)
    have hne : ∀ x, f ≠ K.face x → M₂.face (κb (ν (g f))) ≠ M₂.face (κb (ν x)) := fun x hx e =>
      hx ((PBR.face_base' k (P₂.face_base' k hb) f).symm.trans ((PBR.face_eq_iff k _ _).2 e))
    refine VertexChain.injective k PBR (e₁.symm.trans ((hoff _ ?_ ?_).trans ?_))
    · exact fun e => hne _ hf (e.trans (congrArg _ hd₂'.symm))
    · exact fun e => hne _ hf' (e.trans (congrArg _ (hinj₂ hfQ).symm))
    · simp only [Function.comp_apply] at hff e₂ ⊢
      rw [hff, e₂]
  refine ⟨⟨Dk, Vk, Ek, Fk, K, s, g, gB, hgB, U, hgY, ι₀ ∘ κa ∘ ν, R ∘ₗ A' ∘ₗ T₀, L, Q,
    R₀, X₀, Y₀, J₀, K₀, s₀, g₀, U₀, μ₀, j₀, m₀, A₀, hj₀, hjn₀, hU₀,
    R₂, X₂, Y₂, J₂, K₂, s₂, g₂, U₂, μ₂, j₂, m₂, A₂, hj₂, hjn₂, hU₂,
    hinjK, congrArg ι₀ hd₀', hL, (hsq' Q).symm.trans (congrArg ι₂ hd₂'),
    (hsq' (K.flip Q)).symm.trans hfQ, fun x => ?_, hoffK,
    hA₀, ?_, fun x => congrArg ι₀ (hμ₀ x),
    hA₂, ?_, fun x => (congrArg ι₂ (hμ₂ x)).trans (hsq' (j₂ x)), fun x => ⟨heq₀ _, ?_⟩⟩⟩
  · refine (PG.map_walk k x).trans (List.filter_congr fun y _ => ?_)
    exact decide_eq_decide.2 (hrange y)
  · rw [← List.map_map, hm₀, List.map_append, List.map_map, hla', hlr']
  · rw [← List.map_map, hm₂, List.map_append, List.map_map, hlb']
    exact congrArg _ ((List.map_congr_left fun x _ => (hsq x).symm).trans hlr')
  · rw [heq₂, ← hQ'']
    simp only [LinearMap.comp_apply]
    rw [hAB]

end ShortProofs.TuraevViroExtended
