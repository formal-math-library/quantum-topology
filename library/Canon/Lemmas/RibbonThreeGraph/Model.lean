/-
The class in the space of 3-graphs of a graph given on any set of half-edges.
-/
import Canon.Lemmas.RibbonThreeGraph.SpaceWeight

/-!
# Classes of graphs given on any set of half-edges

A trivalent graph with a cyclic order at every vertex may be given by two permutations of a set
of half-edges: the rotation `rot` and the permutation `pair` that exchanges the two half-edges
of an edge. If it is isomorphic to a 3-graph, it has a class in the space of 3-graphs; otherwise,
in particular when it is not connected, it is given the class `0`. With this class the relations
of the space hold for all such graphs. A graph that is obtained from a fixed one by moving the
half-edges through a permutation `τ` has the class `twistClass rot pair τ`.

## Main results

* `RibbonThreeGraph.modelClass_eq`: the class of a graph isomorphic to a 3-graph.
* `RibbonThreeGraph.twistClass_mul_swap`: the antisymmetry relation.
* `RibbonThreeGraph.twistClass_ihx`: the IHX relation.
-/

open FockGoncharov

namespace RibbonThreeGraph

variable {Ω Ω' : Type*}

/-- The graph with the rotation `rot` and the edges `pair` is isomorphic to the 3-graph `G`. -/
def IsModel (rot pair : Equiv.Perm Ω) {n : ℕ} (G : RibbonThreeGraph (Fin n)) : Prop :=
  ∃ f : Ω ≃ Fin n × Bool, (∀ x, f (pair x) = otherEnd (f x)) ∧ ∀ x, f (rot x) = G.rot (f x)

/-- A graph isomorphic to a graph with a model has the same model. -/
theorem IsModel.comp {rot pair : Equiv.Perm Ω} {rot' pair' : Equiv.Perm Ω'} {n : ℕ}
    {G : RibbonThreeGraph (Fin n)} (h : IsModel rot pair G) (e : Ω' ≃ Ω)
    (hp : ∀ x, e (pair' x) = pair (e x)) (hr : ∀ x, e (rot' x) = rot (e x)) :
    IsModel rot' pair' G := by
  obtain ⟨f, hfp, hfr⟩ := h
  exact ⟨e.trans f, fun x => by simp [hp, hfp], fun x => by simp [hr, hfr]⟩

/-- Two models of one graph are isomorphic. -/
theorem IsModel.isIso {rot pair : Equiv.Perm Ω} {n n' : ℕ} {G : RibbonThreeGraph (Fin n)}
    {G' : RibbonThreeGraph (Fin n')} (h : IsModel rot pair G) (h' : IsModel rot pair G') :
    G.IsIso G' := by
  obtain ⟨f, hfp, hfr⟩ := h
  obtain ⟨f', hfp', hfr'⟩ := h'
  refine ⟨f.symm.trans f', fun d => ?_, fun d => ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective d
    simp [← hfp, hfp']
  · obtain ⟨x, rfl⟩ := f.surjective d
    simp [← hfr, hfr']

variable (R : Type*) [CommRing R]

open Classical in
/-- The class in the space of 3-graphs of the graph with the rotation `rot` and the edges `pair`:
the class of a 3-graph isomorphic to it, and `0` if there is none. -/
noncomputable def modelClass (rot pair : Equiv.Perm Ω) : Space R :=
  if h : ∃ p : Σ n : ℕ, RibbonThreeGraph (Fin n), IsModel rot pair p.2 then
    Space.mk R h.choose.2 else 0

variable {R}

/-- The class of a graph isomorphic to a 3-graph is the class of that 3-graph. -/
theorem modelClass_eq {rot pair : Equiv.Perm Ω} {n : ℕ} {G : RibbonThreeGraph (Fin n)}
    (h : IsModel rot pair G) : modelClass R rot pair = Space.mk R G := by
  have hex : ∃ p : Σ n : ℕ, RibbonThreeGraph (Fin n), IsModel rot pair p.2 := ⟨⟨n, G⟩, h⟩
  rw [modelClass, dif_pos hex]
  exact Space.mk_eq_of_isIso R _ _ (hex.choose_spec.isIso h)

/-- The class of a graph without a model is `0`. -/
theorem modelClass_eq_zero {rot pair : Equiv.Perm Ω}
    (h : ∀ (n : ℕ) (G : RibbonThreeGraph (Fin n)), ¬IsModel rot pair G) :
    modelClass R rot pair = 0 :=
  dif_neg fun ⟨⟨n, G⟩, hG⟩ => h n G hG

/-- Isomorphic graphs have the same class. -/
theorem modelClass_congr {rot pair : Equiv.Perm Ω} {rot' pair' : Equiv.Perm Ω'} (e : Ω' ≃ Ω)
    (hp : ∀ x, e (pair' x) = pair (e x)) (hr : ∀ x, e (rot' x) = rot (e x)) :
    modelClass R rot' pair' = modelClass R rot pair := by
  by_cases h : ∃ (n : ℕ) (G : RibbonThreeGraph (Fin n)), IsModel rot pair G
  · obtain ⟨n, G, hG⟩ := h
    rw [modelClass_eq hG, modelClass_eq (hG.comp e hp hr)]
  · push Not at h
    rw [modelClass_eq_zero h, modelClass_eq_zero fun n G hG => h n G (hG.comp e.symm
      (fun x => by rw [Equiv.symm_apply_eq, hp, Equiv.apply_symm_apply])
      (fun x => by rw [Equiv.symm_apply_eq, hr, Equiv.apply_symm_apply]))]

/-- A 3-graph is a model of itself. -/
theorem isModel_self {n : ℕ} (G : RibbonThreeGraph (Fin n)) : IsModel G.rot otherEnd G :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-! ### Moving half-edges -/

variable (R) in
/-- The class of the graph obtained from the graph with the rotation `rot` and the edges `pair`
by moving every half-edge `x` to the place `τ x`. -/
noncomputable def twistClass (rot pair τ : Equiv.Perm Ω) : Space R :=
  modelClass R (τ * rot * τ⁻¹) pair

variable {rot pair : Equiv.Perm Ω}

/-- Renaming the half-edges by a permutation that keeps the edges does not change the class. -/
theorem twistClass_mul_left {τ κ : Equiv.Perm Ω} (h : ∀ x, κ (pair x) = pair (κ x)) :
    twistClass R rot pair (κ * τ) = twistClass R rot pair τ :=
  (modelClass_congr (R := R) κ h fun x => by simp).symm

/-- Moving the half-edges through an automorphism of the rotation does not change the class. -/
theorem twistClass_mul_right {τ μ : Equiv.Perm Ω} (h : ∀ x, μ (rot x) = rot (μ x)) :
    twistClass R rot pair (τ * μ) = twistClass R rot pair τ := by
  have hμ : τ * μ * rot * (τ * μ)⁻¹ = τ * rot * τ⁻¹ := by
    refine Equiv.ext fun x => ?_
    simp [h]
  rw [twistClass, twistClass, hμ]

/-- Two ways of moving the half-edges give the same class if, after renaming the half-edges by a
permutation that keeps the edges, they differ by an automorphism of the rotation. -/
theorem twistClass_congr {τ τ' κ μ : Equiv.Perm Ω} (hκ : ∀ x, κ (pair x) = pair (κ x))
    (hμ : ∀ x, μ (rot x) = rot (μ x)) (h : ∀ x, κ (τ x) = τ' (μ x)) :
    twistClass R rot pair τ = twistClass R rot pair τ' := by
  rw [← twistClass_mul_left hκ, ← twistClass_mul_right (τ := τ') hμ,
    show κ * τ = τ' * μ from Equiv.ext h]

/-- Paths in the graph with the rotation `rot` and the edges `pair`. -/
def Reach (rot pair : Equiv.Perm Ω) : Ω → Ω → Prop :=
  Relation.ReflTransGen fun a b => b = rot a ∨ b = pair a

/-- If the half-edges moved by `σ` are joined by paths in the new graph, then moving the
half-edges of a graph isomorphic to a 3-graph through `σ` gives such a graph, whose model is the
reattached 3-graph. -/
theorem IsModel.exists_reattach {n : ℕ} {G : RibbonThreeGraph (Fin n)} {f : Ω ≃ Fin n × Bool}
    (hfp : ∀ x, f (pair x) = otherEnd (f x)) (hfr : ∀ x, f (rot x) = G.rot (f x))
    (σ : Equiv.Perm Ω)
    (hσ : ∀ a b, σ a ≠ a → σ b ≠ b → Reach (σ * rot * σ⁻¹) pair a b) :
    ∃ G' : RibbonThreeGraph (Fin n),
      G'.toTrivalentRibbonGraph = G.toTrivalentRibbonGraph.reattach (f.permCongr σ) ∧
        IsModel (σ * rot * σ⁻¹) pair G' := by
  have hσrot : ∀ x, f ((σ * rot * σ⁻¹) x) =
      (G.toTrivalentRibbonGraph.reattach (f.permCongr σ)).rot (f x) := fun x => by
    have hsymm : (f.permCongr σ).symm (f x) = f (σ.symm x) := by
      rw [Equiv.symm_apply_eq, Equiv.permCongr_apply]
      simp
    change _ = f.permCongr σ (G.rot ((f.permCongr σ).symm (f x)))
    rw [hsymm, ← hfr, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  refine ⟨⟨G.toTrivalentRibbonGraph.reattach (f.permCongr σ), fun hE => ⟨hE, ?_⟩⟩, rfl,
    f, hfp, hσrot⟩
  intro d d'
  obtain ⟨a, rfl⟩ := f.surjective d
  obtain ⟨b, rfl⟩ := f.surjective d'
  suffices hab : Reach (σ * rot * σ⁻¹) pair a b by
    induction hab with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      refine ih.tail ?_
      rcases hxy with rfl | rfl
      · exact Or.inl (hσrot x)
      · exact Or.inr (hfp x)
  · have hmove : ∀ x, Reach (σ * rot * σ⁻¹) pair x (σ x) ∧
        Reach (σ * rot * σ⁻¹) pair (σ x) x := by
      intro x
      by_cases hx : σ x = x
      · rw [hx]
        exact ⟨.refl, .refl⟩
      · have hx' : σ (σ x) ≠ σ x := fun h => hx (σ.injective h)
        exact ⟨hσ _ _ hx hx', hσ _ _ hx' hx⟩
    have hold := (G.isConnected_of_nonempty hE).2 (f a) (f b)
    have key : ∀ {p q : Fin n × Bool},
        Relation.ReflTransGen (fun s t => t = G.rot s ∨ t = otherEnd s) p q →
          Reach (σ * rot * σ⁻¹) pair (f.symm p) (f.symm q) := by
      intro p q hpq
      induction hpq with
      | refl => exact .refl
      | @tail s t _ hst ih =>
        refine ih.trans ?_
        obtain ⟨x, rfl⟩ := f.surjective s
        rcases hst with rfl | rfl
        · rw [← hfr, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          refine ((hmove x).1.trans (.single (Or.inl ?_))).trans (hmove (rot x)).2
          simp
        · rw [← hfp, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact .single (Or.inr rfl)
    simpa [Reach] using key hold

/-- A swap is carried to a swap by a bijection. -/
theorem permCongr_swap [DecidableEq Ω] [DecidableEq Ω'] (f : Ω ≃ Ω') (a b : Ω) :
    f.permCongr (Equiv.swap a b) = Equiv.swap (f a) (f b) := by
  refine Equiv.ext fun z => ?_
  obtain ⟨x, rfl⟩ := f.surjective z
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, f.injective.map_swap]

variable [DecidableEq Ω]

/-- The antisymmetry relation: exchanging the places of the two half-edges after `x` at its
vertex changes the sign of the class. -/
theorem twistClass_mul_swap (τ : Equiv.Perm Ω) (x : Ω) :
    twistClass R rot pair (τ * Equiv.swap (rot x) (rot (rot x))) =
      -twistClass R rot pair τ := by
  have key : ∀ (τ : Equiv.Perm Ω) {n : ℕ} {G : RibbonThreeGraph (Fin n)},
      IsModel (τ * rot * τ⁻¹) pair G → ∃ G' : RibbonThreeGraph (Fin n),
        IsModel (τ * Equiv.swap (rot x) (rot (rot x)) * rot *
          (τ * Equiv.swap (rot x) (rot (rot x)))⁻¹) pair G' ∧
        Space.mk R G + Space.mk R G' = 0 := by
    intro τ n G hG
    obtain ⟨f, hfp, hfr⟩ := hG
    have hr : ∀ z, f (τ (rot z)) = G.rot (f (τ z)) := fun z => by
      have h := hfr (τ z)
      simpa using h
    have h3 : ∀ z, rot (rot (rot z)) = z := fun z =>
      τ.injective (f.injective (by rw [hr, hr, hr, G.rot_rot_rot]))
    have hne : ∀ z, rot z ≠ z := fun z h => G.rot_ne (f (τ z)) (by rw [← hr, h])
    set s := Equiv.swap (rot x) (rot (rot x)) with hs
    have hσ : τ * s * τ⁻¹ = Equiv.swap (τ (rot x)) (τ (rot (rot x))) := by
      rw [hs]
      exact (Equiv.swap_apply_apply τ _ _).symm
    have hconj : τ * s * τ⁻¹ * (τ * rot * τ⁻¹) * (τ * s * τ⁻¹)⁻¹ =
        τ * s * rot * (τ * s)⁻¹ := by group
    have hxb : x ≠ rot x := (hne x).symm
    have hxc : x ≠ rot (rot x) := fun h => hne x (by
      have h' := congrArg rot h
      rwa [h3] at h')
    obtain ⟨G', hG', hmodel⟩ := IsModel.exists_reattach (G := G) hfp hfr (τ * s * τ⁻¹) (by
      rw [hconj]
      have e1 : (τ * s * rot * (τ * s)⁻¹) (τ (rot (rot x))) = τ (rot x) := by
        simp [hs]
      have e2 : (τ * s * rot * (τ * s)⁻¹) (τ (rot x)) = τ x := by
        simp [hs, h3, Equiv.swap_apply_of_ne_of_ne hxb hxc]
      have e3 : (τ * s * rot * (τ * s)⁻¹) (τ x) = τ (rot (rot x)) := by
        simp [hs, Equiv.swap_apply_of_ne_of_ne hxb hxc]
      intro a b ha hb
      rw [hσ] at ha hb
      have hmem : ∀ c, Equiv.swap (τ (rot x)) (τ (rot (rot x))) c ≠ c →
          c = τ (rot x) ∨ c = τ (rot (rot x)) := fun c hc => by
        by_contra h
        push Not at h
        exact hc (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
      rcases hmem a ha with rfl | rfl <;> rcases hmem b hb with rfl | rfl
      · exact .refl
      · exact Relation.ReflTransGen.head (Or.inl e2.symm) (.single (Or.inl e3.symm))
      · exact .single (Or.inl e1.symm)
      · exact .refl)
    refine ⟨G', hconj ▸ hmodel, Space.mk_add_mk_of_reverseAt R G G' (f (τ x)) ?_⟩
    rw [hG', hσ, permCongr_swap]
    simp only [hr]
    rfl
  rw [twistClass, twistClass]
  by_cases h : ∃ (n : ℕ) (G : RibbonThreeGraph (Fin n)), IsModel (τ * rot * τ⁻¹) pair G
  · obtain ⟨n, G, hG⟩ := h
    obtain ⟨G', hG', hsum⟩ := key τ hG
    rw [modelClass_eq hG, modelClass_eq hG', eq_neg_of_add_eq_zero_right hsum]
  · push Not at h
    rw [modelClass_eq_zero h, neg_zero, modelClass_eq_zero]
    intro n G hG
    obtain ⟨G', hG', -⟩ := key _ hG
    rw [mul_assoc τ, Equiv.swap_mul_self, mul_one] at hG'
    exact h n G' hG'

/-- The IHX relation: if the half-edges at the places `τ x` and `τ y` form an edge and `x` and
`y` lie at different vertices, the classes of the graph and of its graphs `H` and `X` at this
edge satisfy `I - H + X = 0`. -/
theorem twistClass_ihx (τ : Equiv.Perm Ω) (x y : Ω) (hxy : pair (τ x) = τ y)
    (hne : ¬rot.SameCycle x y) :
    twistClass R rot pair τ -
      twistClass R rot pair (τ * (Equiv.swap (rot x) (rot (rot x)) *
        Equiv.swap (rot (rot x)) (rot y) * Equiv.swap (rot y) (rot (rot y)))) +
      twistClass R rot pair (τ * (Equiv.swap (rot (rot x)) (rot y) *
        Equiv.swap (rot y) (rot (rot y)))) = 0 := by
  set H := Equiv.swap (rot x) (rot (rot x)) * Equiv.swap (rot (rot x)) (rot y) *
    Equiv.swap (rot y) (rot (rot y)) with hH
  set X := Equiv.swap (rot (rot x)) (rot y) * Equiv.swap (rot y) (rot (rot y)) with hX
  -- the six half-edges around the edge, their images, and the paths between them
  have facts : ∀ (τ₀ : Equiv.Perm Ω) (n : ℕ) (G : RibbonThreeGraph (Fin n)),
      IsModel (τ₀ * rot * τ₀⁻¹) pair G → (τ₀ = τ ∨ τ₀ = τ * H ∨ τ₀ = τ * X) →
      ∀ σ ∈ ({τ, τ * H, τ * X} : Set (Equiv.Perm Ω)),
      ∀ a b, (σ * τ₀⁻¹) a ≠ a → (σ * τ₀⁻¹) b ≠ b → Reach (σ * rot * σ⁻¹) pair a b := by
    intro τ₀ n G hG hτ₀ σ hσ
    obtain ⟨f, hfp, hfr⟩ := hG
    have hr : ∀ z, f (τ₀ (rot z)) = G.rot (f (τ₀ z)) := fun z => by
      have h := hfr (τ₀ z)
      simpa using h
    have h3 : ∀ z, rot (rot (rot z)) = z := fun z =>
      τ₀.injective (f.injective (by rw [hr, hr, hr, G.rot_rot_rot]))
    have h1 : ∀ z, rot z ≠ z := fun z h => G.rot_ne (f (τ₀ z)) (by rw [← hr, h])
    have h2 : ∀ z, rot (rot z) ≠ z := fun z h => h1 z (by
      have h' := congrArg rot h
      rw [h3] at h'
      exact h'.symm)
    have hp : ∀ z, pair (pair z) = z := fun z => f.injective (by
      rw [hfp, hfp]
      rcases f z with ⟨e, _ | _⟩ <;> rfl)
    have hback : pair (τ y) = τ x := by rw [← hxy, hp]
    set u := x
    set a := rot x with ha
    set b := rot a with hb
    set v := y
    set c := rot y with hc
    set e := rot c with he
    have su : ∀ z ∈ [u, a, b], rot.SameCycle u z := by
      intro z hz
      fin_cases hz
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have sv : ∀ z ∈ [v, c, e], rot.SameCycle v z := by
      intro z hz
      fin_cases hz
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have cross : ∀ z ∈ [u, a, b], ∀ w ∈ [v, c, e], z ≠ w := fun z hz w hw h =>
      hne ((su z hz).trans (h ▸ (sv w hw).symm))
    have d1 : u ≠ v := cross _ (by simp) _ (by simp)
    have d2 : u ≠ c := cross _ (by simp) _ (by simp)
    have d3 : u ≠ e := cross _ (by simp) _ (by simp)
    have d4 : a ≠ v := cross _ (by simp) _ (by simp)
    have d5 : a ≠ c := cross _ (by simp) _ (by simp)
    have d6 : a ≠ e := cross _ (by simp) _ (by simp)
    have d7 : b ≠ v := cross _ (by simp) _ (by simp)
    have d8 : b ≠ c := cross _ (by simp) _ (by simp)
    have d9 : b ≠ e := cross _ (by simp) _ (by simp)
    have q1 : u ≠ a := (h1 u).symm
    have q2 : u ≠ b := (h2 u).symm
    have q3 : a ≠ b := (h1 a).symm
    have q4 : v ≠ c := (h1 v).symm
    have q5 : v ≠ e := (h2 v).symm
    have q6 : c ≠ e := (h1 c).symm
    have hσu : σ u = τ u ∧ σ v = τ v := by
      rcases hσ with rfl | rfl | rfl <;>
        simp [hH, hX, Equiv.swap_apply_def, d2, d3, q1, q2, q4, q5, d4.symm, d7.symm]
    -- the half-edges at the places of the edge see all six places
    have hreach : ∀ z ∈ [u, a, b, v, c, e], Reach (σ * rot * σ⁻¹) pair (σ u) (σ z) ∧
        Reach (σ * rot * σ⁻¹) pair (σ z) (σ u) := by
      have step : ∀ z, Reach (σ * rot * σ⁻¹) pair (σ z) (σ (rot z)) := fun z =>
        .single (Or.inl (by simp))
      have back : ∀ z, Reach (σ * rot * σ⁻¹) pair (σ (rot z)) (σ z) := fun z => by
        have h := (step (rot z)).trans (step (rot (rot z)))
        rwa [h3] at h
      have edge : Reach (σ * rot * σ⁻¹) pair (σ u) (σ v) ∧
          Reach (σ * rot * σ⁻¹) pair (σ v) (σ u) := by
        rw [hσu.1, hσu.2]
        exact ⟨.single (Or.inr hxy.symm), .single (Or.inr hback.symm)⟩
      intro z hz
      fin_cases hz
      · exact ⟨.refl, .refl⟩
      · exact ⟨step u, back u⟩
      · exact ⟨(step u).trans (step a), (back a).trans (back u)⟩
      · exact edge
      · exact ⟨edge.1.trans (step v), (back v).trans edge.2⟩
      · exact ⟨(edge.1.trans (step v)).trans (step c), ((back c).trans (back v)).trans edge.2⟩
    -- a moved place is the place of one of the six half-edges
    have hmem : ∀ p, (σ * τ₀⁻¹) p ≠ p → ∃ z ∈ [u, a, b, v, c, e], σ z = p := by
      intro p hp'
      refine ⟨σ⁻¹ p, ?_, by simp⟩
      by_contra hz
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      obtain ⟨z, rfl⟩ := σ.surjective p
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hz
      obtain ⟨-, za, zb, -, zc, ze⟩ := hz
      have hfix : ∀ σ' ∈ ({τ, τ * H, τ * X} : Set (Equiv.Perm Ω)), σ' z = τ z := by
        intro σ' hσ'
        rcases hσ' with rfl | rfl | rfl <;>
          simp [hH, hX, Equiv.swap_apply_of_ne_of_ne za zb, Equiv.swap_apply_of_ne_of_ne zb zc,
            Equiv.swap_apply_of_ne_of_ne zc ze]
      apply hp'
      have h0 : τ₀ z = σ z := by
        rw [hfix σ hσ, hfix τ₀ (by rcases hτ₀ with h | h | h <;> simp [h])]
      rw [Equiv.Perm.mul_apply, ← h0, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact h0.symm
    intro p q hp' hq'
    obtain ⟨z, hz, rfl⟩ := hmem p hp'
    obtain ⟨w, hw, rfl⟩ := hmem q hq'
    exact (hreach z hz).2.trans (hreach w hw).1
  have move : ∀ (τ₀ : Equiv.Perm Ω) (n : ℕ) (G : RibbonThreeGraph (Fin n)),
      IsModel (τ₀ * rot * τ₀⁻¹) pair G → (τ₀ = τ ∨ τ₀ = τ * H ∨ τ₀ = τ * X) →
      ∀ σ ∈ ({τ, τ * H, τ * X} : Set (Equiv.Perm Ω)),
      ∀ f : Ω ≃ Fin n × Bool, (∀ z, f (pair z) = otherEnd (f z)) →
      (∀ z, f ((τ₀ * rot * τ₀⁻¹) z) = G.rot (f z)) → ∃ G' : RibbonThreeGraph (Fin n),
        G'.toTrivalentRibbonGraph =
          G.toTrivalentRibbonGraph.reattach (f.permCongr (σ * τ₀⁻¹)) ∧
        IsModel (σ * rot * σ⁻¹) pair G' := by
    intro τ₀ n G hG hτ₀ σ hσ f hfp hfr
    have hconj : σ * τ₀⁻¹ * (τ₀ * rot * τ₀⁻¹) * (σ * τ₀⁻¹)⁻¹ = σ * rot * σ⁻¹ := by group
    obtain ⟨G', h, h'⟩ := IsModel.exists_reattach (G := G) hfp hfr (σ * τ₀⁻¹)
      (by rw [hconj]; exact facts τ₀ n G hG hτ₀ σ hσ)
    exact ⟨G', h, hconj ▸ h'⟩
  rw [twistClass, twistClass, twistClass]
  by_cases h : ∃ (n : ℕ) (G : RibbonThreeGraph (Fin n)), IsModel (τ * rot * τ⁻¹) pair G
  · obtain ⟨n, G, hG⟩ := h
    obtain ⟨f, hfp, hfr⟩ := hG
    obtain ⟨GH, hGH, hmH⟩ := move τ n G ⟨f, hfp, hfr⟩ (Or.inl rfl) (τ * H) (by simp) f hfp hfr
    obtain ⟨GX, hGX, hmX⟩ := move τ n G ⟨f, hfp, hfr⟩ (Or.inl rfl) (τ * X) (by simp) f hfp hfr
    rw [modelClass_eq (⟨f, hfp, hfr⟩ : IsModel (τ * rot * τ⁻¹) pair G), modelClass_eq hmH,
      modelClass_eq hmX]
    have hr : ∀ z, f (τ (rot z)) = G.rot (f (τ z)) := fun z => by
      have h := hfr (τ z)
      simpa using h
    have hd : otherEnd (f (τ x)) = f (τ y) := by rw [← hfp, hxy]
    refine Space.mk_sub_mk_add_mk_of_ihx R G GH GX (f (τ x)) ?_ ?_ ?_
    · rw [hd]
      exact fun hs => hne ((sameCycle_iff_of_semiconj (τ.trans f) rot G.rot
        (fun z => by simp [hr]) x y).1 hs)
    · rw [hGH, TrivalentRibbonGraph.ihxH, hd, ← hr, ← hr, ← hr, ← hr]
      congr 1
      refine Equiv.ext fun z => ?_
      obtain ⟨w, rfl⟩ := (τ.trans f).surjective z
      simp only [hH, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, f.injective.map_swap, τ.injective.map_swap]
    · rw [hGX, TrivalentRibbonGraph.ihxX, hd, ← hr, ← hr, ← hr, ← hr]
      congr 1
      refine Equiv.ext fun z => ?_
      obtain ⟨w, rfl⟩ := (τ.trans f).surjective z
      simp only [hX, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply, f.injective.map_swap, τ.injective.map_swap]
  · push Not at h
    have hzero : ∀ σ ∈ ({τ * H, τ * X} : Set (Equiv.Perm Ω)),
        modelClass R (σ * rot * σ⁻¹) pair = 0 := by
      intro σ hσ
      refine modelClass_eq_zero fun n G hG => ?_
      obtain ⟨f, hfp, hfr⟩ := hG
      obtain ⟨G', -, hm⟩ := move σ n G ⟨f, hfp, hfr⟩
        (by rcases hσ with rfl | rfl <;> simp) τ (by simp) f hfp hfr
      exact h n G' hm
    rw [modelClass_eq_zero h, hzero _ (by simp), hzero _ (by simp), sub_zero, add_zero]

end RibbonThreeGraph
