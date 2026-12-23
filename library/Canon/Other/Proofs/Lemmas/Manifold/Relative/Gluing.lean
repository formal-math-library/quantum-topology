import Canon.Other.Proofs.Lemmas.Manifold.Relative.Homotopy
import Mathlib.Topology.Subpath

/-!
# Gluing relative first classes

A space is covered by two closed pieces that meet in a seam near which it can be pushed into the
seam inside either piece, and each point of the seam is joined inside it to the relative set. Then
a relative class that restricts to zero on both pieces is zero.

## Main results

* `Canon.RelativeCohomologyOne.eq_zero_of_closed_halves`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon.RelativeCohomologyOne

variable {P Q X : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  {A : Type} [AddCommGroup A]

/-- A zero-simplex at a point. -/
abbrev pointSimplex (x : X) : SingularSimplex X 0 := ContinuousMap.const _ x

/-- On a path a coboundary is the increment of the cochain. -/
lemma coboundary_pathSimplex (g : SingularSimplex X 0 → A) {x y : X} (γ : Path x y) :
    singularCoboundary X A 0 g (Hurewicz.pathSimplex γ) =
      g (pointSimplex y) - g (pointSimplex x) := by
  have : Subsingleton (stdSimplex ℝ (Fin 1)) := inferInstance
  have e0 : SingularSimplex.face (Hurewicz.pathSimplex γ : SingularSimplex X 1) 0 =
      pointSimplex y :=
    ContinuousMap.ext fun w ↦ by
      rw [Subsingleton.elim w (stdSimplex.vertex 0)]
      simp [SingularSimplex.face, Hurewicz.pathSimplex, stdSimplex.map_vertex, pointSimplex]
  have e1 : SingularSimplex.face (Hurewicz.pathSimplex γ : SingularSimplex X 1) 1 =
      pointSimplex x :=
    ContinuousMap.ext fun w ↦ by
      rw [Subsingleton.elim w (stdSimplex.vertex 0)]
      simp [SingularSimplex.face, Hurewicz.pathSimplex, stdSimplex.map_vertex, pointSimplex]
  simp [singularCoboundary, Fin.sum_univ_two, e0, e1, sub_eq_add_neg]

/-- A cocycle that vanishes on all paths vanishes. -/
lemma eq_zero_of_forall_path {f : SingularSimplex X 1 → A}
    (h : ∀ (x y : X) (γ : Path x y), f (Hurewicz.pathSimplex γ) = 0) : f = 0 :=
  funext fun ρ ↦ by
    let e : stdSimplex ℝ (Fin 2) ≃ₜ I := stdSimplexHomeomorphUnitInterval
    let γ : Path (ρ (e.symm 0)) (ρ (e.symm 1)) :=
      { toFun := fun t ↦ ρ (e.symm t)
        continuous_toFun := by fun_prop
        source' := rfl
        target' := rfl }
    have hρ : Hurewicz.pathSimplex γ = ρ :=
      ContinuousMap.ext fun w ↦ congrArg ρ (e.symm_apply_apply w)
    rw [← hρ]
    exact h _ _ γ

/-- A relative class that restricts to zero on two closed pieces filling the space is zero, if
each point of the seam is joined in the seam to the relative set and near the seam the space is
pushed into the seam along tracks in one piece. -/
theorem eq_zero_of_closed_halves {sP : Set P} {sQ : Set Q} {s : Set X} (a : C(P, X))
    (b : C(Q, X)) (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hab : range a ∪ range b = univ) (hsa : MapsTo a sP s) (hsb : MapsTo b sQ s)
    (hsa' : a ⁻¹' s ⊆ sP) (hsb' : b ⁻¹' s ⊆ sQ)
    (hseam : ∀ p q, a p = b q → ∃ (p₀ : P) (q₀ : Q) (γ : Path p p₀) (δ : Path q q₀),
      p₀ ∈ sP ∧ q₀ ∈ sQ ∧ ∀ t, a (γ t) = b (δ t))
    (hloc : ∀ x ∈ range a ∩ range b, ∃ U ∈ 𝓝 x, ∃ H : C(I × U, X),
      (∀ u, H (0, u) = u) ∧ (∀ u, H (1, u) ∈ range a) ∧
        ∀ u, (∀ t, H (t, u) ∈ range a) ∨ ∀ t, H (t, u) ∈ range b)
    (c : RelativeCohomologyOne X A s) (h₁ : map a hsa c = 0) (h₂ : map b hsb c = 0) : c = 0 := by
  classical
  obtain ⟨f, rfl⟩ := mk_surjective c
  rw [map_mk, mk_eq_zero] at h₁ h₂
  obtain ⟨gP, hgP, hfP⟩ := h₁
  obtain ⟨gQ, hgQ, hfQ⟩ := h₂
  have vP : ∀ {p p' : P} (γ : Path p p'), f.1 (Hurewicz.pathSimplex (γ.map a.continuous)) =
      gP (pointSimplex p') - gP (pointSimplex p) := fun γ ↦
    ((congrFun hfP (Hurewicz.pathSimplex γ)).symm.trans (coboundary_pathSimplex gP γ) :)
  have vQ : ∀ {q q' : Q} (γ : Path q q'), f.1 (Hurewicz.pathSimplex (γ.map b.continuous)) =
      gQ (pointSimplex q') - gQ (pointSimplex q) := fun γ ↦
    ((congrFun hfQ (Hurewicz.pathSimplex γ)).symm.trans (coboundary_pathSimplex gQ γ) :)
  have zP : ∀ p ∈ sP, gP (pointSimplex p) = 0 := fun p hp ↦
    hgP _ (by rintro _ ⟨w, rfl⟩; exact hp)
  have zQ : ∀ q ∈ sQ, gQ (pointSimplex q) = 0 := fun q hq ↦
    hgQ _ (by rintro _ ⟨w, rfl⟩; exact hq)
  let G : X → A := fun x ↦ if h : x ∈ range a then gP (pointSimplex h.choose) else
    gQ (pointSimplex ((hab.ge (mem_univ x)).resolve_left h).choose)
  have hGa : ∀ p, G (a p) = gP (pointSimplex p) := fun p ↦ by
    show (if h : a p ∈ range a then _ else _) = _
    rw [dif_pos (mem_range_self p)]
    exact congrArg (fun p ↦ gP (pointSimplex p))
      (ha.injective (mem_range_self (f := a) p).choose_spec)
  have hGb : ∀ q, G (b q) = gQ (pointSimplex q) := fun q ↦ by
    by_cases h : b q ∈ range a
    · obtain ⟨p, hp⟩ := h
      rw [← hp, hGa]
      obtain ⟨p₀, q₀, γ, δ, hp₀, hq₀, hγδ⟩ := hseam p q hp
      have e : Hurewicz.pathSimplex (γ.map a.continuous) =
          Hurewicz.pathSimplex (δ.map b.continuous) := ContinuousMap.ext fun w ↦ hγδ _
      have h' := (vP γ).symm.trans ((congrArg f.1 e).trans (vQ δ))
      rw [zP p₀ hp₀, zQ q₀ hq₀, zero_sub, zero_sub] at h'
      exact neg_injective h'
    · show (if h : b q ∈ range a then _ else _) = _
      rw [dif_neg h]
      exact congrArg (fun q ↦ gQ (pointSimplex q))
        (hb.injective ((hab.ge (mem_univ (b q))).resolve_left h).choose_spec)
  let F : {x y : X} → Path x y → A := fun {x y} γ ↦
    f.1 (Hurewicz.pathSimplex γ) - (G y - G x)
  have hF_trans : ∀ {x y z : X} (γ : Path x y) (δ : Path y z),
      F (γ.trans δ) = F γ + F δ := fun γ δ ↦ by
    simp only [F, apply_pathSimplex_trans]
    abel
  have hF_hom : ∀ {x y : X} {γ δ : Path x y}, γ.Homotopic δ → F γ = F δ := fun h ↦ by
    simp only [F, apply_pathSimplex_homotopic f h]
  have hFa : ∀ {x y : X} (γ : Path x y), (∀ t, γ t ∈ range a) → F γ = 0 := by
    intro x y γ hγ
    obtain ⟨p, hp⟩ : x ∈ range a := γ.source ▸ hγ 0
    obtain ⟨p', hp'⟩ : y ∈ range a := γ.target ▸ hγ 1
    subst hp hp'
    let lift : Path p p' :=
      { toFun := fun t ↦ ha.isEmbedding.toHomeomorph.symm ⟨γ t, hγ t⟩
        continuous_toFun := ha.isEmbedding.toHomeomorph.symm.continuous.comp
          (γ.continuous.subtype_mk _)
        source' := ha.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext γ.source)
        target' := ha.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext γ.target) }
    have e : lift.map a.continuous = γ := Path.ext (funext fun t ↦
      congrArg Subtype.val (ha.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ t, hγ t⟩))
    show f.1 (Hurewicz.pathSimplex γ) - (G (a p') - G (a p)) = 0
    rw [← e, vP, hGa, hGa, sub_self]
  have hFb : ∀ {x y : X} (γ : Path x y), (∀ t, γ t ∈ range b) → F γ = 0 := by
    intro x y γ hγ
    obtain ⟨p, hp⟩ : x ∈ range b := γ.source ▸ hγ 0
    obtain ⟨p', hp'⟩ : y ∈ range b := γ.target ▸ hγ 1
    subst hp hp'
    let lift : Path p p' :=
      { toFun := fun t ↦ hb.isEmbedding.toHomeomorph.symm ⟨γ t, hγ t⟩
        continuous_toFun := hb.isEmbedding.toHomeomorph.symm.continuous.comp
          (γ.continuous.subtype_mk _)
        source' := hb.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext γ.source)
        target' := hb.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext γ.target) }
    have e : lift.map b.continuous = γ := Path.ext (funext fun t ↦
      congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ t, hγ t⟩))
    show f.1 (Hurewicz.pathSimplex γ) - (G (b p') - G (b p)) = 0
    rw [← e, vQ, hGb, hGb, sub_self]
  have hsmall : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ {y z : X} (γ : Path y z), (∀ t, γ t ∈ U) → F γ = 0 := by
    intro x
    by_cases hxa : x ∈ range a
    · by_cases hxb : x ∈ range b
      · obtain ⟨U, hU, H, hH0, hH1, hHr⟩ := hloc x ⟨hxa, hxb⟩
        refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, fun {y z} γ hγ ↦ ?_⟩
        let L : C(I × I, X) := H.comp ⟨fun q ↦ (q.1, ⟨γ q.2, interior_subset (hγ q.2)⟩),
          continuous_fst.prodMk ((γ.continuous.comp continuous_snd).subtype_mk _)⟩
        have hL0 : ∀ v, L (0, v) = γ v := fun v ↦ hH0 _
        let s₀ : Path ((0 : I), (0 : I)) (1, 0) :=
          { toFun := fun u ↦ (u, 0), continuous_toFun := by fun_prop, source' := rfl
            target' := rfl }
        let t₁ : Path ((1 : I), (0 : I)) (1, 1) :=
          { toFun := fun v ↦ (1, v), continuous_toFun := by fun_prop, source' := rfl
            target' := rfl }
        let t₀ : Path ((0 : I), (0 : I)) (0, 1) :=
          { toFun := fun v ↦ (0, v), continuous_toFun := by fun_prop, source' := rfl
            target' := rfl }
        let s₁ : Path ((0 : I), (1 : I)) (1, 1) :=
          { toFun := fun u ↦ (u, 1), continuous_toFun := by fun_prop, source' := rfl
            target' := rfl }
        have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
        have hh := hF_hom ((SimplyConnectedSpace.paths_homotopic (s₀.trans t₁)
          (t₀.trans s₁)).map L)
        rw [Path.map_trans, Path.map_trans, hF_trans, hF_trans] at hh
        have z₁ : F (t₁.map L.continuous) = 0 := hFa _ fun v ↦ hH1 _
        have z₀ : F (s₀.map L.continuous) = 0 :=
          (hHr ⟨γ 0, interior_subset (hγ 0)⟩).elim (fun h ↦ hFa _ fun u ↦ h u)
            fun h ↦ hFb _ fun u ↦ h u
        have z₂ : F (s₁.map L.continuous) = 0 :=
          (hHr ⟨γ 1, interior_subset (hγ 1)⟩).elim (fun h ↦ hFa _ fun u ↦ h u)
            fun h ↦ hFb _ fun u ↦ h u
        rw [z₀, z₁, z₂, add_zero, add_zero] at hh
        have ey : L (0, 0) = y := (hL0 0).trans γ.source
        have ez : L (0, 1) = z := (hL0 1).trans γ.target
        have eγ : Hurewicz.pathSimplex (t₀.map L.continuous) = Hurewicz.pathSimplex γ :=
          ContinuousMap.ext fun w ↦ hL0 _
        show f.1 (Hurewicz.pathSimplex γ) - (G z - G y) = 0
        rw [← eγ, ← ey, ← ez]
        exact hh.symm
      · exact ⟨(range b)ᶜ, hb.isClosed_range.isOpen_compl, hxb, fun γ hγ ↦ hFa γ fun t ↦
          (hab.ge (mem_univ _)).resolve_right (hγ t)⟩
    · exact ⟨(range a)ᶜ, ha.isClosed_range.isOpen_compl, hxa, fun γ hγ ↦ hFb γ fun t ↦
        (hab.ge (mem_univ _)).resolve_left (hγ t)⟩
  choose U hUo hxU hUF using hsmall
  have hall : ∀ {y z : X} (γ : Path y z), F γ = 0 := by
    intro y z γ
    obtain ⟨t, ht0, htm, ⟨N, hN⟩, htU⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun x ↦ γ ⁻¹' U x) (fun x ↦ (hUo x).preimage γ.continuous)
      fun v _ ↦ mem_iUnion.2 ⟨γ v, hxU _⟩
    have key : ∀ n, F (γ.subpath (t 0) (t n)) = 0 := by
      intro n
      induction n with
      | zero =>
        rw [Path.subpath_self]
        have e := hF_trans (Path.refl (γ (t 0))) (Path.refl (γ (t 0)))
        rw [Path.refl_trans_refl, left_eq_add] at e
        exact e
      | succ n ih =>
        obtain ⟨x, hx⟩ := htU n
        rw [← hF_hom ⟨Path.Homotopy.subpathTransSubpath γ (t 0) (t n) (t (n + 1))⟩, hF_trans, ih,
          zero_add]
        refine hUF x _ fun v ↦ hx ?_
        have hv : Icc.convexComb (t n) (t (n + 1)) v ∈ uIcc (t n) (t (n + 1)) :=
          (Path.range_subpathAux (t n) (t (n + 1))).le (mem_range_self v)
        rwa [uIcc_of_le (htm n.le_succ)] at hv
    have h := key N
    rw [hN N le_rfl, ht0] at h
    have eγ : Hurewicz.pathSimplex (γ.subpath 0 1) = Hurewicz.pathSimplex γ :=
      ContinuousMap.ext fun w ↦ by
        show γ.subpath 0 1 _ = γ _
        rw [Path.subpath_zero_one]
        rfl
    show f.1 (Hurewicz.pathSimplex γ) - (G z - G y) = 0
    rw [← eγ]
    refine Eq.trans ?_ h
    show _ = f.1 (Hurewicz.pathSimplex (γ.subpath 0 1)) - (G (γ 1) - G (γ 0))
    exact congrArg₂ (fun u v ↦ f.1 (Hurewicz.pathSimplex (γ.subpath 0 1)) - (G u - G v))
      γ.target.symm γ.source.symm
  let g : SingularSimplex X 0 → A := fun ρ ↦ G (ρ (stdSimplex.vertex 0))
  have hg : g ∈ relativeCochains X A s 0 := fun ρ hρ ↦ by
    have hx : ρ (stdSimplex.vertex 0) ∈ s := hρ ⟨_, rfl⟩
    show G (ρ (stdSimplex.vertex 0)) = 0
    rcases hab.ge (mem_univ (ρ (stdSimplex.vertex 0))) with ⟨p, hp⟩ | ⟨q, hq⟩
    · rw [← hp, hGa]
      exact zP p (hsa' (show a p ∈ s from hp ▸ hx))
    · rw [← hq, hGb]
      exact zQ q (hsb' (show b q ∈ s from hq ▸ hx))
  refine mk_eq_zero.2 ⟨g, hg, (sub_eq_zero.1 ?_).symm⟩
  refine eq_zero_of_forall_path fun x y γ ↦ ?_
  show f.1 (Hurewicz.pathSimplex γ) - singularCoboundary X A 0 g (Hurewicz.pathSimplex γ) = 0
  rw [coboundary_pathSimplex]
  exact hall γ

/-- Classes with equal restrictions to the two pieces are equal. -/
theorem eq_of_closed_halves {sP : Set P} {sQ : Set Q} {s : Set X} (a : C(P, X))
    (b : C(Q, X)) (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hab : range a ∪ range b = univ) (hsa : MapsTo a sP s) (hsb : MapsTo b sQ s)
    (hsa' : a ⁻¹' s ⊆ sP) (hsb' : b ⁻¹' s ⊆ sQ)
    (hseam : ∀ p q, a p = b q → ∃ (p₀ : P) (q₀ : Q) (γ : Path p p₀) (δ : Path q q₀),
      p₀ ∈ sP ∧ q₀ ∈ sQ ∧ ∀ t, a (γ t) = b (δ t))
    (hloc : ∀ x ∈ range a ∩ range b, ∃ U ∈ 𝓝 x, ∃ H : C(I × U, X),
      (∀ u, H (0, u) = u) ∧ (∀ u, H (1, u) ∈ range a) ∧
        ∀ u, (∀ t, H (t, u) ∈ range a) ∨ ∀ t, H (t, u) ∈ range b)
    (c c' : RelativeCohomologyOne X A s) (h₁ : map a hsa c = map a hsa c')
    (h₂ : map b hsb c = map b hsb c') : c = c' :=
  sub_eq_zero.1 (eq_zero_of_closed_halves a b ha hb hab hsa hsb hsa' hsb' hseam hloc _
    (by rw [map_sub, h₁, sub_self]) (by rw [map_sub, h₂, sub_self]))

end Canon.RelativeCohomologyOne

end
