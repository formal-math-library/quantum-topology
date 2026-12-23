/-
The strand model of the A2 spider realized by representations of U_q(sl_3).
-/
import Canon.Lemmas.Skein.Spider.A2.Action
import Canon.Lemmas.Skein.Spider.A2.Strands
import Canon.Lemmas.WebCategory.StrandRealization

/-!
# The state sum of A2 webs as a functor

The quantum state sum of webs, read in the coordinates of the natural module of `U_q(sl_3)` and
its dual, is a functor from the spider to representations.

## Main definitions

* `Skein.A2Layers.realization`: the coordinates of the colours.
* `Skein.A2Layers.stateFunctor`: the functor.

## Main results

* `Skein.A2Layers.wordCoord_rho`: the generators act on coordinates by `actE`, `actF`, `actK`.
* `Skein.A2Layers.exists_realizes_piece`: every piece is a morphism.
* `Skein.A2Layers.map_vertex_ne_zero`: no vertex goes to zero.
-/

noncomputable section

namespace Skein.A2Layers

open CategoryTheory MonoidalCategory Finsupp QuantumGroup PresentedBicategory PlanarWebSignature
open scoped TensorProduct

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The modules of the colours with their coordinates. -/
def realization : StrandRealization (strands q)
    (Uq K q (RootDatum.rootLattice (glCartan 3))) where
  obj c := repOf q (upOf c)
  coord c := coordOf q (upOf c)
  coord_injective c := coordOf_injective q (upOf c)
  range_coord c := range_coordOf q (upOf c)

/-- A list in front of a combination of lists. -/
theorem consLists_single_tmul (e : End) (w : List End →₀ K) :
    StrandRealization.consLists K End (single e 1 ⊗ₜ[K] w) = w.mapDomain (List.cons e) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [TensorProduct.tmul_add, map_add, hf, hg, mapDomain_add]
  | single σ r => rw [StrandRealization.consLists_single, one_mul, mapDomain_single]

omit hq in
/-- The operators on an end in front of combinations of lists. -/
theorem act_consLists (i : Fin 2) (u : End →₀ K) (w : List End →₀ K) :
    actE q i (StrandRealization.consLists K End (u ⊗ₜ[K] w)) =
        StrandRealization.consLists K End (endE i u ⊗ₜ[K] actK q i w + u ⊗ₜ[K] actE q i w) ∧
      actF q i (StrandRealization.consLists K End (u ⊗ₜ[K] w)) =
        StrandRealization.consLists K End
          (endF i u ⊗ₜ[K] w + endK q i (-1) u ⊗ₜ[K] actF q i w) ∧
      actK q i (StrandRealization.consLists K End (u ⊗ₜ[K] w)) =
        StrandRealization.consLists K End (endK q i 1 u ⊗ₜ[K] actK q i w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [TensorProduct.add_tmul, map_add] at hf hg ⊢
    exact ⟨by rw [hf.1, hg.1]; abel, by rw [hf.2.1, hg.2.1]; abel, by rw [hf.2.2, hg.2.2]⟩
  | single e r =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      simp only [TensorProduct.tmul_add, map_add] at hf hg ⊢
      exact ⟨by rw [hf.1, hg.1]; abel, by rw [hf.2.1, hg.2.1]; abel, by rw [hf.2.2, hg.2.2]⟩
    | single σ t =>
      rw [← smul_single_one e r, ← smul_single_one σ t]
      simp only [map_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, ← smul_add,
        StrandRealization.consLists_single, one_mul, actE_single, actF_single, actK_single,
        one_smul, map_add, consLists_single_tmul]
      obtain ⟨x, j⟩ := e
      have hw : (q : K) ^ comp i (wsum ((x, j) :: σ)) =
          (q : K) ^ comp i (weight (x, j)) * (q : K) ^ comp i (wsum σ) := by
        rw [← zpow_add₀ q.ne_zero]
        congr 1
        fin_cases i <;> simp [comp, wsum]
      refine ⟨?_, ?_, ?_⟩ <;> congr 2
      · simp only [stateE, endE, linearCombination_single, one_smul]
        split_ifs <;> simp [StrandRealization.consLists_single]
      · simp only [stateF, endF, endK, linearCombination_single, one_smul, neg_one_mul]
        congr 1
        · split_ifs <;> simp [StrandRealization.consLists_single]
        · rw [← smul_single_one _ ((q : K) ^ _), ← TensorProduct.smul_tmul', map_smul,
            consLists_single_tmul]
      · simp [endK, StrandRealization.consLists_single, hw]

/-- The generators act on the coordinates of a word by their operators on lists. -/
theorem wordCoord_rho (i : Fin 2) : ∀ (x : List A2.signature.Colour)
    (a : (tensorWord (realization q).obj x).V),
    (realization q).wordCoord x ((tensorWord (realization q).obj x).ρ (Uq.E K q _ i) a) =
        actE q i ((realization q).wordCoord x a) ∧
      (realization q).wordCoord x ((tensorWord (realization q).obj x).ρ (Uq.F K q _ i) a) =
        actF q i ((realization q).wordCoord x a) ∧
      (realization q).wordCoord x
          ((tensorWord (realization q).obj x).ρ (Uq.K K q _ (Finsupp.single i 1)) a) =
        actK q i ((realization q).wordCoord x a)
  | [], (a : K) => by
    obtain ⟨hK, hEF⟩ := (Uq.uniqueHopfAlgebra K q
      (RootDatum.rootLattice (glCartan 3))).default.2.2
    refine ⟨?_, ?_, ?_⟩
    · change Finsupp.single ([] : List End) (Hopf.trivialRep K _ (Uq.E K q _ i) a) =
        actE q i (Finsupp.single [] a)
      simp [Hopf.trivialRep, (hEF i).2.2.1, stateE]
    · change Finsupp.single ([] : List End) (Hopf.trivialRep K _ (Uq.F K q _ i) a) =
        actF q i (Finsupp.single [] a)
      simp [Hopf.trivialRep, (hEF i).2.2.2.1, stateF]
    · change Finsupp.single ([] : List End)
          (Hopf.trivialRep K _ (Uq.K K q _ (Finsupp.single i 1)) a) =
        actK q i (Finsupp.single [] a)
      simp [Hopf.trivialRep, (hK _).2.1, comp, wsum]
  | c :: x, a => by
    obtain ⟨a, rfl⟩ : ∃ b : (repOf q (upOf c)).V ⊗[K] (tensorWord (realization q).obj x).V,
        b = a := ⟨a, rfl⟩
    set W : (repOf q (upOf c)).V ⊗[K] (tensorWord (realization q).obj x).V →ₗ[K] (List End →₀ K) :=
      StrandRealization.consLists K End ∘ₗ
        TensorProduct.map (coordOf q (upOf c)) ((realization q).wordCoord x) with hW
    have key : ∀ (g : Uq K q (RootDatum.rootLattice (glCartan 3)))
        (L : (List End →₀ K) →ₗ[K] (List End →₀ K)),
        (∀ u w, W (Hopf.tensorRep (repOf q (upOf c)).ρ (tensorWord (realization q).obj x).ρ g
            (u ⊗ₜ[K] w)) = L (W (u ⊗ₜ[K] w))) →
          W (Hopf.tensorRep (repOf q (upOf c)).ρ (tensorWord (realization q).obj x).ρ g a) =
            L (W a) := fun g L h =>
      LinearMap.congr_fun (TensorProduct.ext' (g := W.comp
        (Hopf.tensorRep (repOf q (upOf c)).ρ (tensorWord (realization q).obj x).ρ g))
          (h := L.comp W) h) a
    refine ⟨key _ _ fun u w => ?_, key _ _ fun u w => ?_, key _ _ fun u w => ?_⟩ <;>
      obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := coordOf_rho q i (upOf c) u <;>
      obtain ⟨hw₁, hw₂, hw₃⟩ := wordCoord_rho i x w <;>
      simp only [hW, LinearMap.comp_apply, TensorProduct.map_tmul]
    · rw [exteriorPower.tensorRep_E, (act_consLists q i _ _).1]
      simp only [map_add, TensorProduct.map_tmul, hu₁, hw₁, hw₃]
    · rw [exteriorPower.tensorRep_F, (act_consLists q i _ _).2.1]
      simp only [map_add, TensorProduct.map_tmul, hu₂, hu₄, hw₂]
    · rw [exteriorPower.tensorRep_K, (act_consLists q i _ _).2.2]
      simp only [TensorProduct.map_tmul, hu₃, hw₃]

/-- An operator on lists that commutes with the generators is a morphism of tensor words. -/
theorem exists_hom_of_commutes {x y : List A2.signature.Colour}
    (L : (List End →₀ K) →ₗ[K] (List End →₀ K))
    (hL : ∀ w ∈ supported K K ((strands q).states x), L w ∈ supported K K ((strands q).states y))
    (hE : ∀ (i : Fin 2), ∀ s ∈ (strands q).states x,
      actE q i (L (single s 1)) = L (actE q i (single s 1)))
    (hF : ∀ (i : Fin 2), ∀ s ∈ (strands q).states x,
      actF q i (L (single s 1)) = L (actF q i (single s 1)))
    (hK : ∀ (i : Fin 2), ∀ s ∈ (strands q).states x,
      actK q i (L (single s 1)) = L (actK q i (single s 1))) :
    ∃ φ : tensorWord (realization q).obj x ⟶ tensorWord (realization q).obj y,
      ∀ a, (realization q).wordCoord y (φ.1 a) = L ((realization q).wordCoord x a) := by
  set R := realization q
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (R.wordCoord y)
    (LinearMap.ker_eq_bot.2 (R.wordCoord_injective y))
  have hf : ∀ a, R.wordCoord y (p (L (R.wordCoord x a))) = L (R.wordCoord x a) := fun a => by
    obtain ⟨b, hb⟩ : L (R.wordCoord x a) ∈ LinearMap.range (R.wordCoord y) := by
      rw [R.range_wordCoord y]
      exact hL _ (R.wordCoord_mem x a)
    rw [← hb]
    exact congrArg _ (LinearMap.congr_fun hp b)
  have hgen : ∀ (g : Uq K q (RootDatum.rootLattice (glCartan 3)))
      (A : (List End →₀ K) →ₗ[K] (List End →₀ K)),
      (∀ z a, R.wordCoord z ((tensorWord R.obj z).ρ g a) = A (R.wordCoord z a)) →
      (∀ s ∈ (strands q).states x, A (L (single s 1)) = L (A (single s 1))) →
      ∀ a, p (L (R.wordCoord x ((tensorWord R.obj x).ρ g a))) =
        (tensorWord R.obj y).ρ g (p (L (R.wordCoord x a))) := by
    intro g A hA hc a
    refine R.wordCoord_injective y ((hf _).trans ?_)
    rw [hA, hA, hf]
    exact (map_eq_of_forall_single (A ∘ₗ L) (L ∘ₗ A) hc (R.wordCoord_mem x a)).symm
  refine ⟨⟨p ∘ₗ L ∘ₗ R.wordCoord x, Hopf.FDRep.mem_intertwiners ?_⟩, hf⟩
  exact exteriorPower.isRepHom_of_generators q
    (fun i a => hgen _ _ (fun z b => (wordCoord_rho q i z b).1) (hE i) a)
    (fun i a => hgen _ _ (fun z b => (wordCoord_rho q i z b).2.1) (hF i) a)
    (fun i a => hgen _ _ (fun z b => (wordCoord_rho q i z b).2.2) (hK i) a)

omit hq in
/-- The operator of a layer with one piece is its state sum. -/
theorem stateOp_layer (p : A2.signature.Piece) (σ : List End) :
    stateOp (strands q).loc (layer K [] p []) (single σ 1) =
      loc (qWeights q) (stripPiece p) σ := by
  have h := (strands q).labelOp_apply (t := σ) p (u := []) (v := []) (pre := []) (post := [])
    List.Forall₂.nil List.Forall₂.nil
  rw [layer, stateOp_ι]
  refine (congrArg _ (by simp)).trans (h.trans ?_)
  simp [embed, strands]
  exact Finsupp.mapDomain_id

/-- Every piece is a morphism. -/
theorem exists_realizes_piece (p : A2.signature.Piece) :
    ∃ φ : tensorWord (realization q).obj p.dom ⟶ tensorWord (realization q).obj p.cod,
      (realization q).Realizes (layer K [] p []) φ := by
  refine exists_hom_of_commutes q (stateOp (strands q).loc (layer K [] p [])) ?_ ?_ ?_ ?_
  · intro w hw
    exact (strands q).stateOp_mem (layer_mem p) hw
  all_goals intro i s hs
  all_goals have hs' : letters s = (stripPiece p).dom := by rw [dom_stripPiece]; exact (mem_states q).1 hs
  all_goals
    have key : ∀ f : List End →₀ K, (∀ τ ∈ f.support, τ ∈ (strands q).states p.dom) →
        stateOp (strands q).loc (layer K [] p []) f =
          linearCombination K (loc (qWeights q) (stripPiece p)) f := fun f hf =>
      map_eq_of_forall_single _ _
        (fun τ _ => by rw [stateOp_layer q p τ, linearCombination_single, one_smul]) hf
  all_goals rw [stateOp_layer q p s]
  · rw [actE_single, one_smul, loc_comm_E q i _ hs', key _ fun τ hτ => ?_]
    exact mem_states_of_letters q p (letters_of_mem_support_stateE q i hτ hs')
  · rw [actF_single, one_smul, loc_comm_F q i _ hs', key _ fun τ hτ => ?_]
    exact mem_states_of_letters q p (letters_of_mem_support_stateF q i hτ hs')
  · rw [loc_comm_K, key _ fun τ hτ => ?_]
    rw [actK_single] at hτ
    rwa [Finset.mem_singleton.1 (support_single_subset hτ)]
where
  /-- A layer with one piece is a web. -/
  layer_mem (p : A2.signature.Piece) :
      layer K [] p [] ∈ webSpan (S := A2.signature) K p.dom p.cod :=
    ι_mem_cells ⟨rfl, rfl, by simp, isDiag_nil_iff.2 (by simp)⟩
  /-- A list with the letters of the lower ends is a state. -/
  mem_states_of_letters (q : Kˣ) (p : A2.signature.Piece) {τ : List End}
      (h : letters τ = (stripPiece p).dom) : τ ∈ (strands q).states p.dom :=
    (mem_states q).2 (by rw [h, dom_stripPiece])
  /-- The raising operators keep the letters. -/
  letters_of_mem_support_stateE (q : Kˣ) (i : Fin 2) : ∀ {σ τ : List End} {w : List Bool},
      τ ∈ (stateE q i σ).support → letters σ = w → letters τ = w
    | [], τ, w, h, _ => by simp [stateE] at h
    | e :: σ, τ, w, h, hw => by
      classical
      subst hw
      rcases Finset.mem_union.1 (support_add h) with h | h
      · split_ifs at h
        · rw [Finset.mem_singleton.1 (support_single_subset h)]; rfl
        · simp at h
      · obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 (mapDomain_support h)
        simp [letters_of_mem_support_stateE q i hτ' rfl]
  /-- The lowering operators keep the letters. -/
  letters_of_mem_support_stateF (q : Kˣ) (i : Fin 2) : ∀ {σ τ : List End} {w : List Bool},
      τ ∈ (stateF q i σ).support → letters σ = w → letters τ = w
    | [], τ, w, h, _ => by simp [stateF] at h
    | e :: σ, τ, w, h, hw => by
      classical
      subst hw
      rcases Finset.mem_union.1 (support_add h) with h | h
      · split_ifs at h
        · rw [Finset.mem_singleton.1 (support_single_subset h)]; rfl
        · simp at h
      · obtain ⟨τ', hτ', rfl⟩ :=
          Finset.mem_image.1 (mapDomain_support (Finsupp.support_smul h))
        simp [letters_of_mem_support_stateF q i hτ' rfl]

omit hq in
/-- What vanishes in the spider acts by zero. -/
theorem stateOp_eq_zero_of_mem_ideal {x y : List A2.signature.Colour} {m : A2.signature.Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (A2.relations q)) () x y) :
    ∀ w ∈ supported K K ((strands q).states x), stateOp (strands q).loc m w = 0 :=
  fun _ hw => (strands q).stateOp_eq_zero
    (fun _ _ _ _ hρ hρc _ hs => stateOp_eq_zero_of_relation q hρ hρc hs) hm hw

/-- The functor of the state sum. -/
abbrev stateFunctor : A2.Spider q ⥤
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3))) :=
  StrandRealization.functor (exists_realizes_piece q) (stateOp_eq_zero_of_mem_ideal q)

/-- A vertex does not act by zero. -/
theorem map_vertex_ne_zero (v : A2.signature.Vertex) :
    (stateFunctor q).map (PlanarWebCategory.vertex (A2.relations q) v) ≠ 0 := by
  intro h
  unfold PlanarWebCategory.vertex at h
  erw [Functor.map_comp, Preadditive.IsIso.comp_right_eq_zero] at h
  have hr := StrandRealization.realizes_map (exists_realizes_piece q)
    (stateOp_eq_zero_of_mem_ideal q) (X := (⟨[]⟩ : A2.Spider q))
    (Y := ⟨[] ++ Piece.cod (S := A2.signature) (.vertex v) ++ []⟩) (m := layer K [] (.vertex v) [])
    (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩) (1 : K)
  have h' : (stateFunctor q).map (PlanarWebCategory.homMk
      (s := (⟨[]⟩ : A2.Spider q)) (t := ⟨[] ++ Piece.cod (S := A2.signature) (.vertex v) ++ []⟩)
      (layer K [] (.vertex v) []) (ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩)) = 0 := h
  rw [h'] at hr
  have hz : stateOp (strands q).loc (layer K [] (.vertex v) []) (single [] 1) = 0 :=
    hr.symm.trans (map_zero _)
  rw [stateOp_layer q (.vertex v) []] at hz
  have hc := congrArg
    (fun f : List End →₀ K => f [(upOf v, 0), (upOf v, 1), (upOf v, 2)]) hz
  simp [stripPiece, loc, Fin.sum_univ_three, qWeights, inversions] at hc

/-- The state sum takes a colour to the module of its end, tensored with the trivial one. -/
def colourIso (c : A2.signature.Colour) :
    (stateFunctor q).obj (PlanarWebCategory.ofColour _ c) ≅ repOf q (upOf c) :=
  ρ_ (repOf q (upOf c))

end Skein.A2Layers
