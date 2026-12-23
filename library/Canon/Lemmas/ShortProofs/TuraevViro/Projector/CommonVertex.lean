/-
A loop at a vertex of a circle against the map.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DiscMaps
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.FanEntries
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarClass

/-!
# A loop at a common vertex of the two surfaces

A common vertex of the surfaces of a relative complex is on a circle, and only its two neighbours
on the circle span edges with it that lie in both.  The link of the vertex is a disc between the
two fans, so a loop at the vertex in front of the map is the loop behind it.

## Main results

* `eq_of_disc_side`, `eq_of_common_edge`: the edges at the vertex that are in both surfaces.
* `exists_common_discMap`: the maps on the circles depend only on the members at the two
  neighbours.
* `loopOperator_comp_map_eq_comp`: the loop commutes with the map.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function StringNet
open _root_.TuraevViro (DiscClosure RelativeComplex discTransport)
open _root_.TuraevViro.Excision (insertAt extractAt)
open _root_.TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)
open scoped Classical TensorProduct

section Geometry

variable {n n' m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} {δ : K.Dart} {j : ι} (hδ : S.face δ = Sum.inr j)

include hδ in
/-- The sides of the circles at the vertex of `δ` go to the vertices next to it. -/
theorem eq_of_disc_side {d : K.Dart} (hd : d.1.2 = δ.1.1) {i : ι}
    (h : S.face d = Sum.inr i ∨ S.face d.swap = Sum.inr i) :
    d.1.1 = δ.1.2 ∨ d.1.1 = (S.rot δ).1.2 := by
  rcases h with h | h
  · have hn : (S.rot⁻¹ * Dart.flip K) d = δ :=
      S.disc_vertex_inj _ _ i j (((S.face_eq_iff d _).2 ⟨1, by rw [zpow_one]⟩).symm.trans h) hδ
        ((next_dart_fst S d).trans hd)
    have : S.rot δ = Dart.flip K d := by rw [← hn]; simp
    exact Or.inr (by rw [this]; rfl)
  · have hn : d.swap = δ := S.disc_vertex_inj _ _ i j h hδ hd
    exact Or.inl (by rw [← hn]; rfl)

include hδ in
/-- An edge of the first surface at the vertex of `δ` that lies in the second goes to a vertex
next to it on the circle. -/
theorem eq_of_common_edge (W : RelativeComplex S S' L Q) {x : Fin n} {e : K.OrdEdge}
    (he : e.1 = (δ.1.1, x) ∨ e.1 = (x, δ.1.1)) {e' : K'.OrdEdge}
    (h : W.sourceEdge e = W.targetEdge e') : x = δ.1.2 ∨ x = (S.rot δ).1.2 := by
  have h' : (W.source e.1.1, W.source e.1.2) = (W.target e'.1.1, W.target e'.1.2) :=
    congrArg Subtype.val h
  have h1 : W.source e.1.1 = W.target e'.1.1 := congrArg Prod.fst h'
  have h2 : W.source e.1.2 = W.target e'.1.2 := congrArg Prod.snd h'
  obtain ⟨i, d, hd, hsub⟩ := W.common_faces _ e.2.2 _ e'.2.2 (by
    rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton,
      h1, h2])
  replace hd : S.face d = Sum.inr i :=
    (StringNet.mem_walk_base_iff S.toMap S.base.2 (Sum.inr i) d).1 hd
  have hne : δ.1.1 ≠ x := by
    rcases he with he | he
    · exact fun e₀ => e.2.1.ne (by rw [he]; exact e₀)
    · exact fun e₀ => e.2.1.ne (by rw [he]; exact e₀.symm)
  have hq : δ.1.1 ∈ ({d.1.1, d.1.2} : Finset (Fin n)) :=
    hsub (by rcases he with he | he <;> simp [he])
  have hx : x ∈ ({d.1.1, d.1.2} : Finset (Fin n)) := hsub (by rcases he with he | he <;> simp [he])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq hx
  rcases hq with hq | hq
  · obtain rfl := hx.resolve_left fun e₀ => hne (hq.trans e₀.symm)
    exact eq_of_disc_side hδ (d := d.swap) (i := i) hq.symm
      (Or.inr (by rw [Dart.swap_swap]; exact hd))
  · obtain rfl := hx.resolve_right fun e₀ => hne (hq.trans e₀.symm)
    exact eq_of_disc_side hδ (d := d) hq.symm (Or.inl hd)

/-- The ends of a simple route with a dart differ. -/
theorem Route.head_ne_last {U : Type} {a b : U} : ∀ {γ : Route U a b}, γ.verts.Nodup →
    γ.darts ≠ [] → a ≠ b
  | .nil _, _, h => absurd rfl h
  | .cons _ γ, hn, _ => fun e => (List.nodup_cons.1 hn).1 (e ▸ γ.last_mem)

end Geometry

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

variable {n m : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (f : Fin n → Fin m)
  (p : Fin m) (q : Fin n) (κ : C)

/-- At the edge from the vertex to the vertex over `u` the pair absorbs the loop by the member
`σ`. -/
def IsMemberAt {l l' : K.OrdEdge → SimpleClass C}
    (β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l' e).out)
    (γ : ∀ e, (l' e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e)
    (u : Fin m) {c c' : SimpleClass C} (σ : StarIdx k p κ u c c') : Prop :=
  ∀ d : K.Dart, d.1.2 = q → f d.1.1 = u →
    ∀ (ex : starObj p u c = starObj q d.1.1 c) (ex' : starObj p u c' = starObj q d.1.1 c'),
      IsLoopPair S q κ l l' β γ (d := d) (d' := d.swap)
        (eqToHom ex.symm ▷ κ ≫ starInj k p κ u c c' σ ≫ eqToHom ex')
        (eqToHom ex'.symm ≫ starProj k p κ u c c' σ ≫ eqToHom ex ▷ κ)

variable {k S f p q κ}

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] in
/-- The colour at an edge into the vertex of the labels with colours at the vertex. -/
theorem starLabels_edge (hf : Function.Injective f) (hp : f q = p)
    (χ₀ : Fin m → Fin m → SimpleClass C) (g : Fin m → SimpleClass C) {d : K.Dart}
    (hd : d.1.2 = q) :
    starLabels p χ₀ g (f (Dart.edge d).1.1) (f (Dart.edge d).1.2) = g (f d.1.1) := by
  have hne : f d.1.1 ≠ p := fun e => d.2.1 ((hf (e.trans hp.symm)).trans hd.symm)
  have hdp : f d.1.2 = p := by rw [hd, hp]
  by_cases hlt : d.1.1 < d.1.2
  · simp [Dart.edge, hlt, starLabels, hne, hdp]
  · simp [Dart.edge, Dart.swap, hlt, starLabels, hdp]

/-- Two given members at two edges at the vertex extend to a pair on all edges. -/
theorem exists_pair_of_members (hf : StrictMono f) (hp : f q = p)
    {l l₁ : K.OrdEdge → SimpleClass C} {g g₁ : Fin m → SimpleClass C}
    (hg : ∀ d : K.Dart, d.1.2 = q → l (Dart.edge d) = g (f d.1.1) ∧
      l₁ (Dart.edge d) = g₁ (f d.1.1))
    {a₀ a₁ : Fin m} (ha : a₀ ≠ a₁) {b b' c c' : SimpleClass C} (hb : g a₀ = b) (hb' : g₁ a₀ = b')
    (hc : g a₁ = c) (hc' : g₁ a₁ = c') (σ₀ : StarIdx k p κ a₀ b b')
    (σ₁ : StarIdx k p κ a₁ c c') :
    ∃ (β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l₁ e).out)
      (γ : ∀ e, (l₁ e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e),
      (∀ e : K.OrdEdge, ¬(e.1.1 = q ∨ e.1.2 = q) →
        β e = offLoopHom S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e ∧
          γ e = offLoopInv S.orientation (loopAt q κ) (fun e => (l e).out)
            (fun e => (l₁ e).out) e) ∧
      IsMemberAt k S f p q κ β γ a₀ σ₀ ∧ IsMemberAt k S f p q κ β γ a₁ σ₁ := by
  subst hp hb hb' hc hc'
  choose D hD hDu using fun e : {e : K.OrdEdge // e.1.1 = q ∨ e.1.2 = q} =>
    existsUnique_dart_to q e.2
  choose b b' hb hpair using fun e => exists_carriedPair (k := k) S hf κ (hD e).1 (hD e).2
    ((congrArg l (hD e).2.symm).trans (hg _ (hD e).1).1)
    ((congrArg l₁ (hD e).2.symm).trans (hg _ (hD e).1).2)
  let β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l₁ e).out := fun e =>
    if he : e.1.1 = q ∨ e.1.2 = q then
      if h : a₀ = f (D ⟨e, he⟩).1.1 then b ⟨e, he⟩ (h ▸ σ₀)
      else if h : a₁ = f (D ⟨e, he⟩).1.1 then b ⟨e, he⟩ (h ▸ σ₁) else 0
    else offLoopHom S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e
  let γ : ∀ e, (l₁ e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e := fun e =>
    if he : e.1.1 = q ∨ e.1.2 = q then
      if h : a₀ = f (D ⟨e, he⟩).1.1 then b' ⟨e, he⟩ (h ▸ σ₀)
      else if h : a₁ = f (D ⟨e, he⟩).1.1 then b' ⟨e, he⟩ (h ▸ σ₁) else 0
    else offLoopInv S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e
  have hD' : ∀ d : K.Dart, d.1.2 = q → ∃ e, D e = d := fun d hd => by
    have he : (Dart.edge d).1.1 = q ∨ (Dart.edge d).1.2 = q := by
      by_cases h : d.1.1 < d.1.2
      · rw [show Dart.edge d = ⟨d.1, h, d.2.2⟩ from dif_pos h]
        exact Or.inr hd
      · rw [show Dart.edge d = ⟨d.swap.1, lt_of_le_of_ne (not_lt.1 h) d.2.1.symm, d.swap.2.2⟩
          from dif_neg h]
        exact Or.inl hd
    exact ⟨⟨_, he⟩, (hDu ⟨_, he⟩ d ⟨hd, rfl⟩).symm⟩
  refine ⟨β, γ, fun e he => ⟨dif_neg he, dif_neg he⟩, fun d hd hu => ?_, fun d hd hu => ?_⟩
  · obtain ⟨e, rfl⟩ := hD' d hd
    obtain rfl : a₀ = f (D e).1.1 := hu.symm
    exact fun ex ex' => hpair e σ₀ β γ ((dif_pos e.2).trans (dif_pos rfl))
      ((dif_pos e.2).trans (dif_pos rfl)) ex ex'
  · obtain ⟨e, rfl⟩ := hD' d hd
    obtain rfl : a₁ = f (D e).1.1 := hu.symm
    exact fun ex ex' => hpair e σ₁ β γ
      ((dif_pos e.2).trans ((dif_neg ha).trans (dif_pos rfl)))
      ((dif_pos e.2).trans ((dif_neg ha).trans (dif_pos rfl))) ex ex'

variable {n' : ℕ} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q) (Y : ι → Center C)
  {q' : Fin n'} {δ : K.Dart} {δ' : K'.Dart} {j : ι} {a₀ a₁ : Fin m}

omit [IsSpherical C] in
/-- **Pairs with the same members act alike on the circles** of the two surfaces. -/
theorem discTransport_comp_map_of_members (hδ : S.face δ = Sum.inr j) (hδq : δ.1.1 = q)
    (hδ' : S'.face δ' = Sum.inr j) (hδq' : δ'.1.1 = q') (hp : W.source q = p)
    (hp' : W.target q' = p) (h₀ : W.source (S.rot δ).1.2 = a₀) (h₁ : W.source δ.1.2 = a₁)
    (h₀' : W.target (S'.rot δ').1.2 = a₀) (h₁' : W.target δ'.1.2 = a₁) (ha : a₀ ≠ a₁)
    (χ₀ : Fin m → Fin m → SimpleClass C) {g g₁ g' g₁' : Fin m → SimpleClass C}
    {l l₁ : K.OrdEdge → SimpleClass C} {l' l₁' : K'.OrdEdge → SimpleClass C}
    (hl : ∀ e, starLabels p χ₀ g (W.source e.1.1) (W.source e.1.2) = l e)
    (hl₁ : ∀ e, starLabels p χ₀ g₁ (W.source e.1.1) (W.source e.1.2) = l₁ e)
    (hl' : ∀ e, starLabels p χ₀ g' (W.target e.1.1) (W.target e.1.2) = l' e)
    (hl₁' : ∀ e, starLabels p χ₀ g₁' (W.target e.1.1) (W.target e.1.2) = l₁' e)
    {b b' c c' : SimpleClass C} (hb : g a₀ = b) (hb' : g₁ a₀ = b') (hc : g a₁ = c)
    (hc' : g₁ a₁ = c') (eb : g' a₀ = b) (eb' : g₁' a₀ = b') (ec : g' a₁ = c) (ec' : g₁' a₁ = c')
    (σ₀ : StarIdx k p κ a₀ b b') (σ₁ : StarIdx k p κ a₁ c c')
    {β : ∀ e, loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e ⟶ (l₁ e).out}
    {γ : ∀ e, (l₁ e).out ⟶ loopColour S.orientation (loopAt q κ) (fun e => (l e).out) e}
    {β' : ∀ e, loopColour S'.orientation (loopAt q' κ) (fun e => (l' e).out) e ⟶ (l₁' e).out}
    {γ' : ∀ e, (l₁' e).out ⟶ loopColour S'.orientation (loopAt q' κ) (fun e => (l' e).out) e}
    (hoff : ∀ e, ¬(e.1.1 = q ∨ e.1.2 = q) →
      β e = offLoopHom S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e ∧
        γ e = offLoopInv S.orientation (loopAt q κ) (fun e => (l e).out) (fun e => (l₁ e).out) e)
    (hoff' : ∀ e, ¬(e.1.1 = q' ∨ e.1.2 = q') →
      β' e = offLoopHom S'.orientation (loopAt q' κ) (fun e => (l' e).out)
          (fun e => (l₁' e).out) e ∧
        γ' e = offLoopInv S'.orientation (loopAt q' κ) (fun e => (l' e).out)
          (fun e => (l₁' e).out) e)
    (hm₀ : IsMemberAt k S W.source p q κ β γ a₀ σ₀) (hm₁ : IsMemberAt k S W.source p q κ β γ a₁ σ₁)
    (hm₀' : IsMemberAt k S' W.target p q' κ β' γ' a₀ σ₀)
    (hm₁' : IsMemberAt k S' W.target p q' κ β' γ' a₁ σ₁)
    (h : ∀ j, S.discSides Y l₁ j = S'.discSides Y l₁' j)
    (h' : ∀ j, S.discSides Y l j = S'.discSides Y l' j) :
    discTransport k h ∘ₗ PiTensorProduct.map (fun j => dressedFace k S.toMap S.orientation
        S.base.1 (S.colours Y) (loopAt q κ) β γ (Sum.inr j)) =
      PiTensorProduct.map (fun j => dressedFace k S'.toMap S'.orientation S'.base.1 (S'.colours Y)
        (loopAt q' κ) β' γ' (Sum.inr j)) ∘ₗ discTransport k h' := by
  subst hp hb hb' hc hc'
  have hcommon : ∀ {g g' : Fin m → SimpleClass C}, g a₀ = g' a₀ → g a₁ = g' a₁ →
      ∀ {e : K.OrdEdge} {e' : K'.OrdEdge}, W.sourceEdge e = W.targetEdge e' →
        starLabels (W.source q) χ₀ g (W.source e.1.1) (W.source e.1.2) =
          starLabels (W.source q) χ₀ g' (W.target e'.1.1) (W.target e'.1.2) := by
    intro g g' e₀ e₁ e e' he
    have hee : (W.source e.1.1, W.source e.1.2) = (W.target e'.1.1, W.target e'.1.2) :=
      congrArg Subtype.val he
    have hee₁ : W.source e.1.1 = W.target e'.1.1 := congrArg Prod.fst hee
    have hee₂ : W.source e.1.2 = W.target e'.1.2 := congrArg Prod.snd hee
    rw [← hee₁, ← hee₂, starLabels, starLabels]
    have key : ∀ x, e.1 = (δ.1.1, x) ∨ e.1 = (x, δ.1.1) →
        g (W.source x) = g' (W.source x) := fun x hx => by
      rcases eq_of_common_edge hδ W hx he with rfl | rfl
      · rw [h₁, e₁]
      · rw [h₀, e₀]
    have hi := W.source_strictMono.injective
    split_ifs with hx hy
    · exact key _ (Or.inl (Prod.ext ((hi hx).trans hδq.symm) rfl))
    · exact key _ (Or.inr (Prod.ext rfl ((hi hy).trans hδq.symm)))
    · rfl
  let inj : ∀ u, starObj (W.source q) u (g u) ⊗ κ ⟶ starObj (W.source q) u (g₁ u) := fun u =>
    if h : a₀ = u then h ▸ starInj k (W.source q) κ a₀ _ _ σ₀
    else if h : a₁ = u then h ▸ starInj k (W.source q) κ a₁ _ _ σ₁ else 0
  let proj : ∀ u, starObj (W.source q) u (g₁ u) ⟶ starObj (W.source q) u (g u) ⊗ κ := fun u =>
    if h : a₀ = u then h ▸ starProj k (W.source q) κ a₀ _ _ σ₀
    else if h : a₁ = u then h ▸ starProj k (W.source q) κ a₁ _ _ σ₁ else 0
  refine discTransport_comp_map_dressedFace k W Y hp'.symm
    (fun e e' he => (hl e).symm.trans ((hcommon eb.symm ec.symm he).trans (hl' e')))
    (fun e e' he => (hl₁ e).symm.trans ((hcommon eb'.symm ec'.symm he).trans (hl₁' e')))
    g g₁ (fun d hd => ⟨(hl _).symm.trans
      (starLabels_edge W.source_strictMono.injective rfl χ₀ g hd),
      (hl₁ _).symm.trans (starLabels_edge W.source_strictMono.injective rfl χ₀ g₁ hd)⟩)
    inj proj (fun d i hd hdi => ?_) (fun d i hd hdi => ?_) hoff hoff' h h'
  · have ex := (starObj_map (C := C) W.source_strictMono q (g (W.source d.1.1)) d.1.1)
    have ex' := (starObj_map (C := C) W.source_strictMono q (g₁ (W.source d.1.1)) d.1.1)
    refine ⟨ex, ex', ?_⟩
    rcases eq_of_disc_side hδ (hd.trans hδq.symm) hdi with hx | hx
    · obtain rfl : a₁ = W.source d.1.1 := by rw [hx, h₁]
      simp only [inj, proj, dif_neg ha, dif_pos]
      exact hm₁ d hd rfl ex ex'
    · obtain rfl : a₀ = W.source d.1.1 := by rw [hx, h₀]
      simp only [inj, proj, dif_pos]
      exact hm₀ d hd rfl ex ex'
  · have ex : ∀ c, starObj (W.source q) (W.target d.1.1) c = starObj (C := C) q' d.1.1 c := fun c =>
      hp' ▸ starObj_map W.target_strictMono q' c d.1.1
    refine ⟨ex _, ex _, ?_⟩
    rcases eq_of_disc_side hδ' (hd.trans hδq'.symm) hdi with hx | hx
    · obtain rfl : a₁ = W.target d.1.1 := by rw [hx, h₁']
      simp only [inj, proj, dif_neg ha, dif_pos]
      exact hm₁' d hd rfl _ _
    · obtain rfl : a₀ = W.target d.1.1 := by rw [hx, h₀']
      simp only [inj, proj, dif_pos]
      exact hm₀' d hd rfl _ _

/-- **The map on the circles of given members.**  Between given labellings of the first surface
before and of the second after, the map depends on the members at the two neighbours alone,
whether the loop is in front of the identification of the circles or behind it. -/
theorem exists_common_discMap (hδ : S.face δ = Sum.inr j) (hδq : δ.1.1 = q)
    (hδ' : S'.face δ' = Sum.inr j) (hδq' : δ'.1.1 = q') (hp : W.source q = p)
    (hp' : W.target q' = p) (h₀ : W.source (S.rot δ).1.2 = a₀) (h₁ : W.source δ.1.2 = a₁)
    (h₀' : W.target (S'.rot δ').1.2 = a₀) (h₁' : W.target δ'.1.2 = a₁) (ha : a₀ ≠ a₁)
    (χ₀ : Fin m → Fin m → SimpleClass C) (gy gx : Fin m → SimpleClass C)
    {ly : K.OrdEdge → SimpleClass C} {lx : K'.OrdEdge → SimpleClass C}
    (hly : ∀ e, starLabels p χ₀ gy (W.source e.1.1) (W.source e.1.2) = ly e)
    (hlx : ∀ e, starLabels p χ₀ gx (W.target e.1.1) (W.target e.1.2) = lx e)
    {b b' c c' : SimpleClass C} (hb : gy a₀ = b) (hb' : gx a₀ = b') (hc : gy a₁ = c)
    (hc' : gx a₁ = c') (σ₀ : StarIdx k p κ a₀ b b') (σ₁ : StarIdx k p κ a₁ c c') :
    ∃ Φ₀ : S.discsSpace k Y ly →ₗ[k] S'.discsSpace k Y lx,
      (∀ (g : Fin m → SimpleClass C) (l₁ : K.OrdEdge → SimpleClass C),
        (∀ e, starLabels p χ₀ g (W.source e.1.1) (W.source e.1.2) = l₁ e) → g a₀ = b' → g a₁ = c' →
        ∀ β γ, (∀ e, ¬(e.1.1 = q ∨ e.1.2 = q) →
          β e = offLoopHom S.orientation (loopAt q κ) (fun e => (ly e).out)
              (fun e => (l₁ e).out) e ∧
            γ e = offLoopInv S.orientation (loopAt q κ) (fun e => (ly e).out)
              (fun e => (l₁ e).out) e) →
        IsMemberAt k S W.source p q κ β γ a₀ σ₀ → IsMemberAt k S W.source p q κ β γ a₁ σ₁ →
        ∀ h : ∀ j, S.discSides Y l₁ j = S'.discSides Y lx j,
          discTransport k h ∘ₗ PiTensorProduct.map (fun j => dressedFace k S.toMap S.orientation
            S.base.1 (S.colours Y) (loopAt q κ) β γ (Sum.inr j)) = Φ₀) ∧
      ∀ (g : Fin m → SimpleClass C) (l' : K'.OrdEdge → SimpleClass C),
        (∀ e, starLabels p χ₀ g (W.target e.1.1) (W.target e.1.2) = l' e) → g a₀ = b → g a₁ = c →
        ∀ β γ, (∀ e, ¬(e.1.1 = q' ∨ e.1.2 = q') →
          β e = offLoopHom S'.orientation (loopAt q' κ) (fun e => (l' e).out)
              (fun e => (lx e).out) e ∧
            γ e = offLoopInv S'.orientation (loopAt q' κ) (fun e => (l' e).out)
              (fun e => (lx e).out) e) →
        IsMemberAt k S' W.target p q' κ β γ a₀ σ₀ → IsMemberAt k S' W.target p q' κ β γ a₁ σ₁ →
        ∀ h : ∀ j, S.discSides Y ly j = S'.discSides Y l' j,
          PiTensorProduct.map (fun j => dressedFace k S'.toMap S'.orientation S'.base.1
            (S'.colours Y) (loopAt q' κ) β γ (Sum.inr j)) ∘ₗ discTransport k h = Φ₀ := by
  have hgd : ∀ (g : Fin m → SimpleClass C) {l : K.OrdEdge → SimpleClass C},
      (∀ e, starLabels p χ₀ g (W.source e.1.1) (W.source e.1.2) = l e) →
      ∀ d : K.Dart, d.1.2 = q → l (Dart.edge d) = g (W.source d.1.1) := fun g l hl d hd =>
    (hl _).symm.trans (starLabels_edge W.source_strictMono.injective hp χ₀ g hd)
  have hgd' : ∀ (g : Fin m → SimpleClass C) {l : K'.OrdEdge → SimpleClass C},
      (∀ e, starLabels p χ₀ g (W.target e.1.1) (W.target e.1.2) = l e) →
      ∀ d : K'.Dart, d.1.2 = q' → l (Dart.edge d) = g (W.target d.1.1) := fun g l hl d hd =>
    (hl _).symm.trans (starLabels_edge W.target_strictMono.injective hp' χ₀ g hd)
  -- the reference pairs
  let lab := fun (g : Fin m → SimpleClass C) (e : L.OrdEdge) => starLabels p χ₀ g e.1.1 e.1.2
  obtain ⟨β₀, γ₀, hoff₀, hm₀, hm₁⟩ := exists_pair_of_members (S := S) W.source_strictMono hp
    (l₁ := lab gx ∘ W.sourceEdge) (fun d hd => ⟨hgd gy hly d hd, hgd gx (fun _ => rfl) d hd⟩)
    ha hb hb' hc hc' σ₀ σ₁
  obtain ⟨β₀', γ₀', hoff₀', hm₀', hm₁'⟩ := exists_pair_of_members (S := S') W.target_strictMono hp'
    (l := lab gy ∘ W.targetEdge) (fun d hd => ⟨hgd' gy (fun _ => rfl) d hd, hgd' gx hlx d hd⟩)
    ha hb hb' hc hc' σ₀ σ₁
  have hy₀ : ∀ i, S.discSides Y ly i = S'.discSides Y (lab gy ∘ W.targetEdge) i := fun i =>
    (S.discSides_congr Y (funext fun e => (hly e).symm) i).trans (W.discSides_eq Y (lab gy) i)
  have hx₀ : ∀ i, S.discSides Y (lab gx ∘ W.sourceEdge) i = S'.discSides Y lx i := fun i =>
    (W.discSides_eq Y (lab gx) i).trans (S'.discSides_congr Y (funext hlx) i)
  refine ⟨PiTensorProduct.map (fun j => dressedFace k S'.toMap S'.orientation S'.base.1
      (S'.colours Y) (loopAt q' κ) β₀' γ₀' (Sum.inr j)) ∘ₗ discTransport k hy₀,
    fun g l₁ hg e₀ e₁ β γ hoff m₀ m₁ h => ?_, fun g l' hg e₀ e₁ β γ hoff m₀ m₁ h => ?_⟩
  · exact discTransport_comp_map_of_members W Y hδ hδq hδ' hδq' hp hp' h₀ h₁ h₀' h₁' ha χ₀ hly hg
      (fun _ => rfl) hlx hb e₀ hc e₁ hb hb' hc hc' σ₀ σ₁ hoff hoff₀' m₀ m₁ hm₀' hm₁' h hy₀
  · exact (discTransport_comp_map_of_members W Y hδ hδq hδ' hδq' hp hp' h₀ h₁ h₀' h₁' ha χ₀ hly
        (fun _ => rfl) hg hlx hb hb' hc hc' e₀ hb' e₁ hc' σ₀ σ₁ hoff₀ hoff hm₀ hm₁ m₀ m₁
        hx₀ h).symm.trans
      (discTransport_comp_map_of_members W Y hδ hδq hδ' hδq' hp hp' h₀ h₁ h₀' h₁' ha χ₀ hly
        (fun _ => rfl) (fun _ => rfl) hlx hb hb' hc hc' hb hb' hc hc' σ₀ σ₁ hoff₀ hoff₀' hm₀ hm₁
        hm₀' hm₁' hx₀ hy₀)

section Sums

variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module k M₁] [AddCommGroup M₂] [Module k M₂]
  [AddCommGroup M₃] [Module k M₃] {J : Type*} [Fintype J]

omit [IsAlgClosed k] in
/-- A multiple of a sum of maps, followed by a map. -/
theorem smul_comp_sum {T : M₂ →ₗ[k] M₃} {N : M₁ →ₗ[k] M₂} {Φ : J → M₁ →ₗ[k] M₂}
    {F : J → M₁ →ₗ[k] M₃} (w o x e : k) (c : J → k) (he : N = e • ∑ s, c s • Φ s)
    (hw : w = o * x) (hF : ∀ s, T ∘ₗ Φ s = F s) :
    w • (T ∘ₗ N) = o • ((x * e) • ∑ s, c s • F s) := by
  subst he hw
  refine LinearMap.ext fun a => ?_
  simp only [← hF, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_smul,
    map_sum, smul_smul, mul_assoc]

omit [IsAlgClosed k] in
/-- A multiple of a sum of maps, after a map. -/
theorem smul_sum_comp {M₄ : Type*} [AddCommGroup M₄] [Module k M₄] {T : M₁ →ₗ[k] M₂}
    {E : M₄ →ₗ[k] M₃} {I : M₂ →ₗ[k] M₄} {Φ : J → M₂ →ₗ[k] M₃}
    {F : J → M₁ →ₗ[k] M₃} (w o x e : k) (c : J → k) (he : E ∘ₗ I = e • ∑ s, c s • Φ s)
    (hw : w = o * x) (hF : ∀ s, Φ s ∘ₗ T = F s) :
    w • (E ∘ₗ I ∘ₗ T) = o • ((x * e) • ∑ s, c s • F s) := by
  rw [← LinearMap.comp_assoc, he]
  subst hw
  refine LinearMap.ext fun a => ?_
  simp only [← hF, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sum_apply, smul_smul,
    mul_assoc]

end Sums

variable (k) (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) [Fintype (SimpleClass C)] [Fintype ι]

omit [Fintype ι] in
/-- The classes of states that meet given ones of both surfaces, with a loop at a common
vertex. -/
theorem sum_class_of_common (hδ : S.face δ = Sum.inr j) (hδq : δ.1.1 = q)
    (hq : W.source q = W.target q') {corners : Finset (Fin m) → Fin 3 → Fin m}
    {R : Finset (Finset (Fin m))}
    (hpos : ∀ t ∈ R, ![W.source q, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R)
    (hall : ∀ x y z, ![W.source q, x, y, z] ∈ Q →
      ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z})
    [Fintype (LabelledState k C L)] {x₀ : LabelledState k C L} {x' : LabelledState k C K'}
    {y : LabelledState k C K}
    (hy : EqOffStar k q (x₀.restrict W.source W.source_strictMono W.image_source_mem k) y)
    (hx : EqOffStar k q' (x₀.restrict W.target W.target_strictMono W.image_target_mem k) x') :
    ∑ z ∈ Finset.univ.filter (EqOffStar k (W.source q) x₀),
        (if h : z.restrict W.source W.source_strictMono W.image_source_mem k = y then
          W.stateWeight k ⟨r.1, r.2.1⟩ D z •
            ((extractAt k S' Y x' ∘ₗ
              loopOperator k S'.toMap S'.orientation S'.base (S'.colours Y) ⟨r.1, r.2.1⟩
                (loopAt q' κ)) ∘ₗ
              insertAt k S' Y (z.restrict W.target W.target_strictMono W.image_target_mem k) ∘ₗ
              discTransport k (fun j => (S.discSides_congr Y (congrArg Sigma.fst h.symm) j).trans
                (W.discSides_eq Y z.1 j)))
        else 0) =
      ∑ z ∈ Finset.univ.filter (EqOffStar k (W.source q) x₀),
        (if h : z.restrict W.target W.target_strictMono W.image_target_mem k = x' then
          W.stateWeight k ⟨r.1, r.2.1⟩ D z •
            (discTransport k (fun j => (W.discSides_eq Y z.1 j).trans
              (S'.discSides_congr Y (congrArg Sigma.fst h) j)) ∘ₗ
              extractAt k S Y (z.restrict W.source W.source_strictMono W.image_source_mem k) ∘ₗ
              loopOperator k S.toMap S.orientation S.base (S.colours Y) ⟨r.1, r.2.1⟩ (loopAt q κ) ∘ₗ
              insertAt k S Y y)
        else 0) := by
  set p := W.source q with hpdef
  have hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2] := fun t ht =>
    (W.isOrientation.1 _ (hpos t ht)).1
  obtain ⟨δ', γ, γ', hδ', hp₁, hγ, hγ', hlink⟩ :=
    exists_isDiscLink_of_disc W hinj hδ (congrArg W.source hδq) hpos hall
  obtain ⟨δ'', hδ'', e₁, h₁', h₀'⟩ := exists_disc_target W hδ
  have hδq' : δ'.1.1 = q' := W.target_strictMono.injective (hp₁.trans hq)
  have hδq'' : δ''.1.1 = q' :=
    W.target_strictMono.injective (e₁.trans ((congrArg W.source hδq).trans hq))
  have hfan := isFanRoute_of_disc (S := S) (f := W.source) hδ hδq hγ
  have hfan' := isFanRoute_of_disc (S := S') (f := W.target) hδ' hδq' hγ'
  have hndA : γ.verts.Nodup := by
    obtain ⟨γ₂, hn, hd⟩ := exists_route_fanSides_disc hδ W.source_strictMono.injective
    rw [Route.verts_eq, hd] at hn
    rwa [Route.verts_eq, hγ]
  have hndB : γ'.verts.Nodup := by
    obtain ⟨γ₂, hn, hd⟩ := exists_route_fanSides_disc hδ' W.target_strictMono.injective
    rw [Route.verts_eq, hd] at hn
    rw [Route.verts_eq, hγ']
    have he : W.target (S'.rot δ').1.2 = W.source (S.rot δ).1.2 := by
      rw [S'.disc_vertex_inj _ _ j j hδ' hδ'' (hδq'.trans hδq''.symm)]
      exact h₀'
    rwa [he] at hn
  have ha := Route.head_ne_last hndA hfan.ne_nil
  set A := γ.verts.toFinset with hA
  set B := γ'.verts.toFinset with hB
  have hsA : ∀ u', s(p, u') ∈ Set.range (fun e : K.OrdEdge =>
      s(W.source e.1.1, W.source e.1.2)) ↔ u' ∈ A := fun u' => by
    rw [hpdef, mem_range_edgePair_iff W.source_strictMono.injective, hA, List.mem_toFinset,
      hfan.mem_verts_iff]
  have hsB : ∀ u', s(p, u') ∈ Set.range (fun e : K'.OrdEdge =>
      s(W.target e.1.1, W.target e.1.2)) ↔ u' ∈ B := fun u' => by
    rw [hq, mem_range_edgePair_iff W.target_strictMono.injective, hB, List.mem_toFinset,
      hfan'.mem_verts_iff]
  obtain ⟨gy, hgy⟩ := exists_readsEnd W.source_strictMono W.image_source_mem rfl hy
  obtain ⟨gx, hgx⟩ := exists_readsEnd (p := p) W.target_strictMono W.image_target_mem hq.symm hx
  obtain ⟨x, hlab⟩ := hgy.exists_lab (hR := hR) W.source_strictMono rfl hfan
  obtain ⟨z', hlab'⟩ := hgx.exists_lab (hR := hR) W.target_strictMono hq.symm hfan'
  have hV := mem_scopeVerts_iff k (readLabels k x₀) (readStates k x₀) hR W.isOrientation
    W.isManifold hpos hall hlink
  have hE := mem_scopeEdges_iff k (readLabels k x₀) (readStates k x₀) hR W.isOrientation
    W.isManifold hpos hall hlink
  let g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) :=
    (fun _ => SimpleClass.unit k C, fun _ => Classical.arbitrary _)
  let G := starConjugation k p κ (readLabels k x₀) (readStates k x₀) corners R hR
  let wt : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) → k := fun g =>
    (∏ t ∈ R, (linkOf k p x₀ hR).weight t g) *
      ∏ u' ∈ (linkOf k p x₀ hR).scopeVerts γ R, starEdgeFactor p W ⟨r.1, r.2.1⟩ u' (g.1 u')
  let off := offWeight p W ⟨r.1, r.2.1⟩ D x₀
  let a₀ := W.source (S.rot δ).1.2
  let a₁ := W.source δ.1.2
  have hex := fun {b b' c c' : SimpleClass C} (hb : gy.1 a₀ = b) (hb' : gx.1 a₀ = b')
      (hc : gy.1 a₁ = c) (hc' : gx.1 a₁ = c') (β : StarIdx k p κ a₀ b b')
      (α : StarIdx k p κ a₁ c c') =>
    exists_common_discMap W Y hδ hδq hδ'' hδq'' rfl hq.symm rfl rfl h₀' h₁' ha
      (readLabels k x₀) gy.1 gx.1 hgy.1 hgx.1 hb hb' hc hc' β α
  let F : ∀ {b b' c c' : SimpleClass C}, G.Idx a₀ b b' → G.Idx a₁ c c' →
      (S.discsSpace k Y y.1 →ₗ[k] S'.discsSpace k Y x'.1) := fun {b b' c c'} β α =>
    if h : gy.1 a₀ = b ∧ gx.1 a₀ = b' ∧ gy.1 a₁ = c ∧ gx.1 a₁ = c' then
      (hex h.1 h.2.1 h.2.2.1 h.2.2.2 β α).choose
    else 0
  rw [sum_eqOffStar hR hV hE g₀ _ (fun g => off •
      if (linkOf k p x₀ hR).Agree γ x g then
        (wt g * ∏ u ∈ B, r.1 (g.1 u) * r.1 (gx.1 u)) • ∑ s : ∀ u : B, G.Idx u (g.1 u) (gx.1 u),
          (∏ d ∈ γ'.darts.toFinset, G.dartCoeff g gx s d) •
            F (s ⟨a₀, List.mem_toFinset.2 γ'.head_mem⟩) (s ⟨a₁, List.mem_toFinset.2 γ'.last_mem⟩)
      else 0) (fun z g hg hz => ?_),
    sum_eqOffStar hR hV hE g₀ _ (fun g => off •
      if (linkOf k p x₀ hR).Agree γ' z' g then
        (wt g * ∏ u ∈ A, r.1 (gy.1 u) * r.1 (g.1 u)) • ∑ s : ∀ u : A, G.Idx u (gy.1 u) (g.1 u),
          (∏ d ∈ γ.darts.toFinset, G.dartCoeff gy g s d) •
            F (s ⟨a₀, List.mem_toFinset.2 γ.head_mem⟩) (s ⟨a₁, List.mem_toFinset.2 γ.last_mem⟩)
      else 0) (fun z g hg hz => ?_)]
  · rw [← Finset.smul_sum, ← Finset.smul_sum]
    refine congrArg (off • ·) (G.sum_extensions_loop_comm r.1
      (fun i => by rw [← sq]; exact sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) wt
      (hlink.sweeps _ (isAcross_starLink k _ _ hR)) hndA hndB
      (linearIndependent_fan _ _ hR γ' fun u' w' h =>
        (mem_states_of_fan W.target_strictMono W.image_target_mem hq.symm hfan' h).2.2.1)
      hA hB rfl rfl hlab hlab' (fun g hg => ?_)
      (fun g hg u' w' huw => (LinkData.mem_extensions _).1 hg |>.2.2 u' w'
        ((hE u' w').2 (mem_states_of_fan W.target_strictMono W.image_target_mem hq.symm hfan' huw)))
      F).symm
    have hAV : A ⊆ (linkOf k p x₀ hR).scopeVerts γ R := Finset.subset_union_left
    have hBV : B ⊆ (linkOf k p x₀ hR).scopeVerts γ R := fun u' hu' => by
      rw [hB, List.mem_toFinset, hfan'.mem_verts_iff] at hu'
      obtain ⟨d, hd, rfl⟩ := hu'
      refine (hV _).2 ⟨fun e => d.2.1 (hd.trans (W.target_strictMono.injective (hq.symm.trans e))),
        ?_⟩
      simpa [hq, ← hd] using W.image_target_mem _ d.2.2
    have h := prod_starEdgeFactor_mul W ⟨r.1, r.2.1⟩ hAV hBV hsA hsB g.1
    dsimp only at h
    rw [sweepWeight_eq_of_nodup hndA]
    show (∏ t ∈ R, (linkOf k p x₀ hR).weight t g) * _ * _ = _
    rw [mul_assoc, h]
    simp only [linkOf, starLink, ← hA]
    ring
  · -- the loop in front of the map
    have hiff := readsEnd_iff_agree (hR := hR) W.target_strictMono hq.symm hfan' hgx hlab' (g' := g)
    have hzt := hz.readsEnd W.target_strictMono W.image_target_mem
    by_cases hgz : (linkOf k p x₀ hR).Agree γ' z' g
    · have ht : z.restrict W.target W.target_strictMono W.image_target_mem k = x' :=
        ((hiff.2 hgz).unique hzt).symm
      rw [if_pos hgz, dif_pos ht]
      have hzs := hz.readsEnd W.source_strictMono W.image_source_mem
      obtain ⟨Φ, he, hΦ⟩ := exists_fanEntries (R := R) (hp := rfl) S W.source_strictMono κ Y hgy hzs
        ⟨r.1, r.2.1⟩ (A := A) (fun u => by rw [hA, List.mem_toFinset, hfan.mem_verts_iff])
        (DD := γ.darts.toFinset) (fun u w => by rw [List.mem_toFinset, hfan.mem_darts_iff]) hR
      refine smul_comp_sum _ off (wt g) _ _ he ?_ fun s => ?_
      · rw [stateWeight_eq_offWeight_mul hV W ⟨r.1, r.2.1⟩ D hpos hinj hall hz]
        simp only [off, wt, linkOf, starLink]
        ring
      obtain ⟨β, γ₁, hs, hoff, hmem⟩ := hΦ s
      rw [hs]
      have e₀ : g.1 a₀ = gx.1 a₀ := LinkData.agree_verts _ hgz hlab' γ'.head_mem
      have e₁' : g.1 a₁ = gx.1 a₁ := LinkData.agree_verts _ hgz hlab' γ'.last_mem
      have hh : gy.1 a₀ = gy.1 a₀ ∧ gx.1 a₀ = g.1 a₀ ∧ gy.1 a₁ = gy.1 a₁ ∧ gx.1 a₁ = g.1 a₁ :=
        ⟨rfl, e₀.symm, rfl, e₁'.symm⟩
      refine Eq.trans ?_ (dif_pos hh).symm
      have hma : ∀ (u : Fin m) (hu : u ∈ A), IsMemberAt k S W.source p q κ β γ₁ u (s ⟨u, hu⟩) := by
        intro u hu d hd e ex ex'
        subst e
        exact hmem d _ (Prod.ext rfl hd) hu ex ex'
      exact (hex hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 _ _).choose_spec.1 g.1 _ hzs.1 rfl rfl β γ₁ hoff
        (hma _ _) (hma _ _) _
    · rw [if_neg hgz, smul_zero, dif_neg fun h => hgz (hiff.1 (by rwa [h] at hzt))]
  · -- the loop behind the map
    have hiff := readsEnd_iff_agree (hR := hR) W.source_strictMono rfl hfan hgy hlab (g' := g)
    have hzs := hz.readsEnd W.source_strictMono W.image_source_mem
    by_cases hgz : (linkOf k p x₀ hR).Agree γ x g
    · have hs' : z.restrict W.source W.source_strictMono W.image_source_mem k = y :=
        ((hiff.2 hgz).unique hzs).symm
      rw [if_pos hgz, dif_pos hs']
      have hzt := hz.readsEnd W.target_strictMono W.image_target_mem
      obtain ⟨Φ, he, hΦ⟩ := exists_fanEntries (R := R) (hp := hq.symm) S' W.target_strictMono κ Y
        hzt hgx ⟨r.1, r.2.1⟩ (A := B) (fun u => by rw [hB, List.mem_toFinset, hfan'.mem_verts_iff])
        (DD := γ'.darts.toFinset) (fun u w => by rw [List.mem_toFinset, hfan'.mem_darts_iff]) hR
      refine smul_sum_comp _ off (wt g) _ _ ((LinearMap.comp_assoc _ _ _).trans he) ?_ fun s => ?_
      · rw [stateWeight_eq_offWeight_mul hV W ⟨r.1, r.2.1⟩ D hpos hinj hall hz]
        simp only [off, wt, linkOf, starLink]
        ring
      obtain ⟨β, γ₁, hs, hoff, hmem⟩ := hΦ s
      rw [hs]
      have e₀ : g.1 a₀ = gy.1 a₀ := LinkData.agree_verts _ hgz hlab γ.head_mem
      have e₁' : g.1 a₁ = gy.1 a₁ := LinkData.agree_verts _ hgz hlab γ.last_mem
      have hh : gy.1 a₀ = g.1 a₀ ∧ gx.1 a₀ = gx.1 a₀ ∧ gy.1 a₁ = g.1 a₁ ∧ gx.1 a₁ = gx.1 a₁ :=
        ⟨e₀.symm, rfl, e₁'.symm, rfl⟩
      refine Eq.trans ?_ (dif_pos hh).symm
      have hma : ∀ (u : Fin m) (hu : u ∈ B),
          IsMemberAt k S' W.target p q' κ β γ₁ u (s ⟨u, hu⟩) := by
        intro u hu d hd e ex ex'
        subst e
        exact hmem d _ (Prod.ext rfl hd) hu ex ex'
      exact (hex hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 _ _).choose_spec.2 g.1 _ hzt.1 rfl rfl β γ₁ hoff
        (hma _ _) (hma _ _) _
    · rw [if_neg hgz, smul_zero, dif_neg fun h => hgz (hiff.1 (by rwa [h] at hzs))]

omit [Fintype ι] in
/-- **A loop at a common vertex commutes with the map.** -/
theorem loopOperator_comp_map_eq_comp (hq : W.source q = W.target q') :
    loopOperator k S'.toMap S'.orientation S'.base (S'.colours Y) ⟨r.1, r.2.1⟩ (loopAt q' κ) ∘ₗ
        W.map k Y r D =
      W.map k Y r D ∘ₗ
        loopOperator k S.toMap S.orientation S.base (S.colours Y) ⟨r.1, r.2.1⟩ (loopAt q κ) := by
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C L) := Fintype.ofFinite _
  obtain ⟨δ, j, hδ, hδq⟩ := exists_disc_of_source_eq_target W hq
  obtain ⟨R, corners, hpos, hinj, hall⟩ := exists_linkCorners (Q := Q) (W.source q)
  refine TuraevViro.Excision.ext_extractAt k S' Y fun x' => ext_insertAt Y fun y => ?_
  refine ((map_comp_insertAt W Y r D (extractAt k S' Y x' ∘ₗ loopOperator k S'.toMap
    S'.orientation S'.base (S'.colours Y) ⟨r.1, r.2.1⟩ (loopAt q' κ)) y).trans ?_).trans
      (extractAt_map_comp W Y r D (loopOperator k S.toMap S.orientation S.base (S.colours Y)
        ⟨r.1, r.2.1⟩ (loopAt q κ) ∘ₗ insertAt k S Y y) x').symm
  refine sum_eq_sum_of_eqOffStar (p := W.source q) fun x₀ => ?_
  have hres : ∀ {n₁ : ℕ} {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {f : Fin n₁ → Fin m}
      (hf : StrictMono f) (hA : ∀ s ∈ K₁.faces, s.image f ∈ L.faces) {q₁ : Fin n₁},
      f q₁ = W.source q → ∀ z, EqOffStar k (W.source q) x₀ z →
        EqOffStar k q₁ (x₀.restrict f hf hA k) (z.restrict f hf hA k) := by
    intro n₁ K₁ f hf hA q₁ hq₁ z hz
    rw [← hq₁] at hz
    exact ⟨fun e h₁ h₂ => hz.1 (mapEdge f hf hA e) (fun h => h₁ (hf.injective h))
      (fun h => h₂ (hf.injective h)), fun t h₁ h₂ h₃ => hz.2 (mapTriangle f hf hA t)
      (fun h => h₁ (hf.injective h)) (fun h => h₂ (hf.injective h))
      (fun h => h₃ (hf.injective h))⟩
  have hs := fun z => hres (q₁ := q) W.source_strictMono W.image_source_mem rfl z
  have ht := fun z => hres (q₁ := q') W.target_strictMono W.image_target_mem hq.symm z
  by_cases hy : EqOffStar k q (x₀.restrict W.source W.source_strictMono W.image_source_mem k) y
  swap
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := hs z (Finset.mem_filter.1 hz).2
    rw [dif_neg fun h => hy (by rwa [h] at hz')]
    split_ifs with h
    · refine Eq.symm ((congrArg (W.stateWeight k ⟨r.1, r.2.1⟩ D z • ·)
        (LinearMap.ext fun v => ?_)).trans (smul_zero _))
      exact (congrArg _ (LinearMap.congr_fun (extractAt_loop_insertAt_eq_zero k S Y q
        ⟨r.1, r.2.1⟩ κ (y := y)
        (y' := z.restrict W.source W.source_strictMono W.image_source_mem k)
        fun h' => hy (hz'.trans h'.symm)) v)).trans (map_zero _)
    · rfl
  by_cases hx : EqOffStar k q' (x₀.restrict W.target W.target_strictMono W.image_target_mem k) x'
  swap
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := ht z (Finset.mem_filter.1 hz).2
    rw [dif_neg (c := z.restrict W.target W.target_strictMono W.image_target_mem k = x')
      fun h => hx (by rwa [h] at hz')]
    split_ifs with h
    · refine (congrArg (W.stateWeight k ⟨r.1, r.2.1⟩ D z • ·)
        (LinearMap.ext fun v => ?_)).trans (smul_zero _)
      exact LinearMap.congr_fun (extractAt_loop_insertAt_eq_zero k S' Y q' ⟨r.1, r.2.1⟩ κ
        (y := z.restrict W.target W.target_strictMono W.image_target_mem k) (y' := x')
        fun h' => hx (hz'.trans h')) _
    · rfl
  exact sum_class_of_common k W Y r D hδ hδq hq hpos hinj hall hy hx

end ShortProofs.TuraevViroExtended
