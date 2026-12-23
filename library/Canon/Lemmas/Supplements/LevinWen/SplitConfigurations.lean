import Canon.Lemmas.FurtherNotions.LevinWen.FixedStates

/-!
# Configurations of split links on the halved graph

A configuration of split links on a graph is one of whole links on the graph with a new vertex in
the middle of every link. These are the configurations in which the spin at a new vertex has the
label of the positive half on both sides. This holds if the spin is stable.

## Main results

* `Supplements.LevinWen.halvedConfig_injective`: they determine the configuration of split links.
* `Supplements.LevinWen.mem_range_halvedConfig`: the configurations of split links.
* `Supplements.LevinWen.mem_range_halvedConfig_of_ne_zero`: the plaquette operators lead from
  configurations of split links to such configurations.
-/

universe v u t

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB StringNet FurtherNotions.LevinWen

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [IsFusion ℂ C] {D V E F : Type t} [Fintype D]
  {Γ : CombinatorialMapB D V E F} {o : Orientation Γ.dual}
  {first : {a : V → D // ∀ v, Γ.vert (a v) = v}}
  {c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s}

/-- A spin at an old vertex is stable if its labels are those of the halves there. -/
theorem isStable_halvedConfig_inl {v : V} : IsStable (halvedConfig c) (Sum.inl v) ↔
    ∀ h, (c (Sum.inr v)).1 h = (c (Sum.inl h.1)).down := by
  refine ⟨fun h k => h ⟨Sum.inl k.1, congrArg Sum.inl k.2⟩, fun h => ?_⟩
  rintro ⟨k | k, hk⟩
  · exact h ⟨k, Sum.inl.inj hk⟩
  · exact (Sum.inr_ne_inl hk).elim

/-- The spin in the middle of a link is stable if the two halves have the same label. -/
theorem isStable_halvedConfig_inr {e : E} : IsStable (halvedConfig c) (Sum.inr e) ↔
    ∀ h, Γ.edge h = e → (c (Sum.inl (Γ.flip h))).down = (c (Sum.inl h)).down := by
  have hp := (posDart_spec Γ.dual o e).2
  refine ⟨fun h k hk => ?_, fun h => ?_⟩
  · exact (h ⟨Sum.inr (Γ.flip k), congrArg Sum.inr ((Γ.edge_flip_eq k).trans hk)⟩).symm.trans
      (h ⟨Sum.inr k, congrArg Sum.inr hk⟩)
  · rintro ⟨k | k, hk⟩
    · exact (Sum.inl_ne_inr hk).elim
    · have hk' : Γ.edge k = e := Sum.inr.inj hk
      rcases (Γ.edge_eq_iff k (posDart Γ.dual o e)).1 (hk'.trans hp.symm) with h' | h'
      · exact congrArg (fun k => (c (Sum.inl k)).down) h'
      · exact (congrArg (fun k => (c (Sum.inl k)).down) h').trans (h k hk')

/-- The spin at an old vertex of the halved graph determines that of split links. -/
theorem spin_ext {v : V} {i j : SplitEdgeSite C Γ o first true (Sum.inr v)}
    (h₁ : i.1 ∘ oldDart v = j.1 ∘ oldDart v) (h₂ : (i.2 : ℕ) = j.2) : i = j := by
  have h : i.1 = j.1 := funext fun k => congrFun h₁ ⟨Sum.inl k.1, congrArg Sum.inl k.2⟩
  exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (fun x =>
    Module.finrank ℂ (𝟙_ C ⟶ vertexWord C Γ o first v x)) h)).2 h₂)

/-- The configuration of the halved graph determines that of split links. -/
theorem halvedConfig_injective : Function.Injective
    (halvedConfig : (∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s) → _) := by
  intro c c' h
  funext s
  rcases s with k | v
  · exact congrFun h (Sum.inl k)
  · have h' := congrFun h (Sum.inr (Sum.inl v))
    exact spin_ext (congrArg Sigma.fst h') (congrArg (fun x : SplitEdgeSite C (halved Γ)
      (halvedOrientation o) (halvedFirst o first) false (Sum.inr (Sum.inl v)) => (x.2 : ℕ)) h')

variable {x : ∀ s : D ⊕ (V ⊕ E), SplitEdgeSite C (halved Γ) (halvedOrientation o)
  (halvedFirst o first) false s}

/-- A configuration of the halved graph is one of split links if the spin in the middle of every
link has the label of the positive half on both sides. -/
theorem mem_range_halvedConfig
    (h : ∀ e k, (x (Sum.inr (Sum.inr e))).1 k = (x (Sum.inl (posDart Γ.dual o e))).down) :
    x ∈ Set.range halvedConfig := by
  have hx : ∀ v, (fun k => (x (Sum.inr (Sum.inl v))).1 ⟨Sum.inl k.1, congrArg Sum.inl k.2⟩) ∘
      oldDart v = (x (Sum.inr (Sum.inl v))).1 := fun v => funext fun k => by
    obtain ⟨k | k, hk⟩ := k
    · rfl
    · exact (Sum.inr_ne_inl hk).elim
  let c : ∀ s : D ⊕ V, SplitEdgeSite C Γ o first true s
    | Sum.inl h => x (Sum.inl h)
    | Sum.inr v => ⟨fun k => (x (Sum.inr (Sum.inl v))).1 ⟨Sum.inl k.1, congrArg Sum.inl k.2⟩,
        Fin.cast (congrArg (fun W => Module.finrank ℂ (𝟙_ C ⟶ W)) ((congrArg _ (hx v).symm).trans
          (vertexWord_halved_inl o first v _))) (x (Sum.inr (Sum.inl v))).2⟩
  refine ⟨c, funext fun s => ?_⟩
  rcases s with k | v | e
  · rfl
  · refine Sigma.ext (hx v) ((Fin.heq_ext_iff ?_).2 rfl)
    exact congrArg (fun x => Module.finrank ℂ (𝟙_ C ⟶ vertexWord C (halved Γ) (halvedOrientation o)
      (halvedFirst o first) (Sum.inl v) x)) (hx v)
  · have he : (fun _ => (c (Sum.inl (posDart Γ.dual o e))).down) = (x (Sum.inr (Sum.inr e))).1 :=
      funext fun k => (h e k).symm
    have h1 := congrArg (fun x => Module.finrank ℂ (𝟙_ C ⟶ vertexWord C (halved Γ)
      (halvedOrientation o) (halvedFirst o first) (Sum.inr e) x)) he
    refine Sigma.ext he ((Fin.heq_ext_iff h1).2 ?_)
    have h2 : (x (Sum.inr (Sum.inr e))).2.1 < 1 := (x (Sum.inr (Sum.inr e))).2.2.trans_eq
      (h1.symm.trans (finrank_vertexWord_halved_inr o first e _))
    exact (Nat.lt_one_iff.1 h2).symm

/-- A stable spin in the middle of a link has the label of each half on both sides. -/
theorem fst_eq_of_isStable {d : D} (h : IsStable x (Sum.inr (Γ.edge d))) (k) :
    (x (Sum.inr (Sum.inr (Γ.edge d)))).1 k = (x (Sum.inl d)).down :=
  (eq_of_finrank_vertexWord_halved_inr_pos o first (x (Sum.inr (Sum.inr (Γ.edge d)))).2.pos k
    ⟨Sum.inr d, rfl⟩).trans (h ⟨Sum.inr d, rfl⟩)

/-- A configuration of the halved graph whose spins are all stable is one of split links. -/
theorem mem_range_halvedConfig_of_isStable (h : ∀ v, IsStable x v) : x ∈ Set.range halvedConfig :=
  mem_range_halvedConfig fun e k => by
    obtain ⟨d, hd⟩ : ∃ d, posDart Γ.dual o e = d := ⟨_, rfl⟩
    obtain rfl : Γ.edge d = e := hd ▸ (posDart_spec Γ.dual o e).2
    rw [hd]
    exact fst_eq_of_isStable (h _) k

variable [Fintype V] [Fintype E] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [PivotalCategoryB C]
  [DaggerCategory C] [IsUnitarySphericalFusion C]
  (B : {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W) //
    ∀ W, IsOrthonormalFamily (B W)})

/-- The plaquette operators of the halved graph lead from configurations of split links to such
configurations. -/
theorem mem_range_halvedConfig_of_ne_zero {p : F} (h : plaquetteEntry B p (halvedConfig c) x ≠ 0) :
    x ∈ Set.range halvedConfig := by
  have hr := locallyRelated_of_ne_zero B h
  refine mem_range_halvedConfig fun e k => ?_
  obtain ⟨d, hd⟩ : ∃ d, posDart Γ.dual o e = d := ⟨_, rfl⟩
  obtain rfl : Γ.edge d = e := hd ▸ (posDart_spec Γ.dual o e).2
  rw [hd]
  by_cases hv : PlaquetteHasVertex (halved Γ) p (Sum.inr (Γ.edge d))
  · exact fst_eq_of_isStable (hr.2.2 _ hv).2 k
  · rw [hr.2.1 _ hv, hr.1 d fun hl => hv (plaquetteHasVertex_of_plaquetteHasLink (Sum.inr d) hl)]
    exact congrArg (fun d => (c (Sum.inl d)).down) hd

end Supplements.LevinWen
