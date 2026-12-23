import Canon.Other.Proofs.Lemmas.Manifold.Relative.Gluing
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SmallCocycles
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Relative first classes of two closed pieces glue

A space is covered by two closed pieces that meet in a seam, and a neighbourhood of the first piece
is pushed into it along tracks that stay in the second piece outside the first. Then relative
classes of the pieces with one restriction to the seam are the restrictions of a class of the
space, the relative set being totally disconnected.

## Main results

* `Canon.RelativeCohomologyOne.exists_of_closed_halves`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Canon.RelativeCohomologyOne

variable {P Q R X : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
  [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- A cocycle is zero on constant simplices. -/
lemma apply_const_eq_zero {F : SingularSimplex X 1 → A} (hF : singularCoboundary X A 1 F = 0)
    (x : X) : F (ContinuousMap.const _ x) = 0 := by
  have h := congrFun hF (ContinuousMap.const _ x : SingularSimplex X 2)
  have hface : ∀ i : Fin 3, SingularSimplex.face (n := 1) (ContinuousMap.const _ x) i =
      (ContinuousMap.const _ x : SingularSimplex X 1) := fun i ↦ ContinuousMap.ext fun _ ↦ rfl
  simpa [singularCoboundary, Fin.sum_univ_three, hface] using h

variable {sP : Set P} {sQ : Set Q} {sR : Set R} {s : Set X}

/-- Classes of two pieces with equal restrictions to the seam have representatives with equal
restrictions to the seam. -/
lemma exists_eq_on_seam (i : C(R, P)) (hi : Injective i) (k : C(R, Q)) (hiR : MapsTo i sR sP)
    (hkR : MapsTo k sR sQ) (hiR' : i ⁻¹' sP ⊆ sR) {cP : RelativeCohomologyOne P A sP}
    {cQ : RelativeCohomologyOne Q A sQ} (h : map i hiR cP = map k hkR cQ) :
    ∃ (fP : relativeCocycles P A sP) (fQ : relativeCocycles Q A sQ), mk fP = cP ∧ mk fQ = cQ ∧
      ∀ ξ : SingularSimplex R 1, fP.1 (i.comp ξ) = fQ.1 (k.comp ξ) := by
  classical
  obtain ⟨fP, rfl⟩ := mk_surjective cP
  obtain ⟨fQ, rfl⟩ := mk_surjective cQ
  rw [map_mk, map_mk, ← sub_eq_zero, ← map_sub, mk_eq_zero] at h
  obtain ⟨g, hg, hgf⟩ := h
  let g' : SingularSimplex P 0 → A := fun τ ↦
    if hx : τ (stdSimplex.vertex 0) ∈ range i then g (pointSimplex hx.choose) else 0
  have hg' : g' ∈ relativeCochains P A sP 0 := fun τ hτ ↦ by
    show (if hx : τ (stdSimplex.vertex 0) ∈ range i then _ else _) = _
    by_cases hx : τ (stdSimplex.vertex 0) ∈ range i
    · rw [dif_pos hx]
      refine hg _ ?_
      rintro _ ⟨w, rfl⟩
      exact hiR' (show i hx.choose ∈ sP by rw [hx.choose_spec]; exact hτ ⟨_, rfl⟩)
    · rw [dif_neg hx]
  have hg'i : ∀ τ : SingularSimplex R 0, g' (i.comp τ) = g τ := fun τ ↦ by
    have hx : (i.comp τ) (stdSimplex.vertex 0) ∈ range i := ⟨_, rfl⟩
    show (if hx : (i.comp τ) (stdSimplex.vertex 0) ∈ range i then _ else _) = _
    rw [dif_pos hx]
    refine congrArg g (ContinuousMap.ext fun w ↦ ?_)
    rw [show w = stdSimplex.vertex 0 from
      @Subsingleton.elim _ (inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))) _ _]
    exact hi hx.choose_spec
  have hδ : singularCoboundary P A 0 g' ∈ relativeCocycles P A sP := by
    refine AddSubgroup.mem_inf.2 ⟨fun τ hτ ↦ ?_, AddMonoidHom.mem_ker.2 (funext fun τ ↦ ?_)⟩
    · show ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • g' (τ.face j) = 0
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hg' _ (by rintro _ ⟨w, rfl⟩; exact hτ ⟨_, rfl⟩), smul_zero]
    · show singularCoboundary P A 1 (singularCoboundary P A 0 g') τ = 0
      have h := evalChain_singularCoboundary (singularCoboundary P A 0 g') τ.toChain
      rw [evalChain_toChain, evalChain_singularCoboundary, singularBoundary_boundary, map_zero] at h
      exact h
  refine ⟨fP - ⟨singularCoboundary P A 0 g', hδ⟩, fQ, ?_, rfl, fun ξ ↦ ?_⟩
  · rw [map_sub, sub_eq_self, mk_eq_zero]
    exact ⟨g', hg', rfl⟩
  · show fP.1 (i.comp ξ) - singularCoboundary P A 0 g' (i.comp ξ) = _
    have h1 : singularCoboundary P A 0 g' (i.comp ξ) = singularCoboundary R A 0 g ξ := by
      show ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • g' (SingularSimplex.face (i.comp ξ) j) =
        ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • g (ξ.face j)
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      exact (congrArg g' (ContinuousMap.ext fun _ ↦ rfl)).trans (hg'i (ξ.face j))
    rw [h1, congrFun hgf ξ]
    show fP.1 (i.comp ξ) - (fP.1 (i.comp ξ) - fQ.1 (k.comp ξ)) = _
    rw [sub_sub_cancel]

/-- Classes of two closed pieces with one restriction to their seam come from a class of the
space. -/
theorem exists_of_closed_halves (a : C(P, X)) (b : C(Q, X)) (ha : IsClosedEmbedding a)
    (hb : IsClosedEmbedding b) (hab : range a ∪ range b = univ) (i : C(R, P)) (k : C(R, Q))
    (hik : ∀ r, a (i r) = b (k r)) (hk : IsEmbedding k)
    (hseam : range a ∩ range b ⊆ range fun r ↦ a (i r)) (hiR : MapsTo i sR sP)
    (hkR : MapsTo k sR sQ) (hiR' : i ⁻¹' sP ⊆ sR) (hsa : MapsTo a sP s) (hsb : MapsTo b sQ s)
    (hs : IsTotallyDisconnected s) {U : Set X} (hU : IsOpen U) (haU : range a ⊆ U)
    (H : C(I × U, X)) (hH₀ : ∀ u, H (0, u) = u) (hH₁ : ∀ u, H (1, u) ∈ range a)
    (hHa : ∀ u : U, (u : X) ∈ range a → ∀ t, H (t, u) = u)
    (hHb : ∀ u : U, (u : X) ∈ range b → ∀ t, H (t, u) ∈ range b)
    (cP : RelativeCohomologyOne P A sP) (cQ : RelativeCohomologyOne Q A sQ)
    (h : map i hiR cP = map k hkR cQ) :
    ∃ c : RelativeCohomologyOne X A s, map a hsa c = cP ∧ map b hsb c = cQ := by
  classical
  have hi : Injective i := fun r r' e ↦ hk.injective (hb.injective
    (((hik r).symm.trans (congrArg a e)).trans (hik r')))
  obtain ⟨fP, fQ, rfl, rfl, hfR⟩ := exists_eq_on_seam i hi k hiR hkR hiR' h
  have cP₀ : ∀ p, fP.1 (ContinuousMap.const _ p) = 0 := apply_const_eq_zero fP.2.2
  have cQ₀ : ∀ q, fQ.1 (ContinuousMap.const _ q) = 0 := apply_const_eq_zero fQ.2.2
  -- lifting simplices into the two pieces
  let liftA : ∀ {n : ℕ} (ξ : SingularSimplex X n), range ξ ⊆ range a → SingularSimplex P n :=
    fun ξ hξ ↦ ⟨fun w ↦ ha.isEmbedding.toHomeomorph.symm ⟨ξ w, hξ ⟨w, rfl⟩⟩,
      ha.isEmbedding.toHomeomorph.symm.continuous.comp (ξ.continuous.subtype_mk _)⟩
  let liftB : ∀ {n : ℕ} (ξ : SingularSimplex X n), range ξ ⊆ range b → SingularSimplex Q n :=
    fun ξ hξ ↦ ⟨fun w ↦ hb.isEmbedding.toHomeomorph.symm ⟨ξ w, hξ ⟨w, rfl⟩⟩,
      hb.isEmbedding.toHomeomorph.symm.continuous.comp (ξ.continuous.subtype_mk _)⟩
  have liftA_eq : ∀ {n} (ξ : SingularSimplex X n) hξ (τ : SingularSimplex P n),
      (∀ w, a (τ w) = ξ w) → liftA ξ hξ = τ := fun ξ hξ τ hτ ↦ ContinuousMap.ext fun w ↦
    ha.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext (hτ w).symm)
  have liftB_eq : ∀ {n} (ξ : SingularSimplex X n) hξ (τ : SingularSimplex Q n),
      (∀ w, b (τ w) = ξ w) → liftB ξ hξ = τ := fun ξ hξ τ hτ ↦ ContinuousMap.ext fun w ↦
    hb.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext (hτ w).symm)
  have hUb : ∀ x, x ∉ range a → x ∈ range b := fun x hx ↦
    (hab.ge (mem_univ x)).resolve_left hx
  -- the value of a track
  let e : stdSimplex ℝ (Fin 2) ≃ₜ I := stdSimplexHomeomorphUnitInterval
  let track : U → SingularSimplex X 1 := fun u ↦ ⟨fun w ↦ H (e w, u), by fun_prop⟩
  let T : X → A := fun x ↦ if hx : x ∈ U ∧ x ∈ range b then
      fQ.1 (liftB (track ⟨x, hx.1⟩) (range_subset_iff.2 fun _ ↦ hHb _ hx.2 _))
    else 0
  have hTa : ∀ x ∈ range a, T x = 0 := fun x hx ↦ by
    by_cases hx' : x ∈ U ∧ x ∈ range b
    · simp only [T, dif_pos hx']
      obtain ⟨q, hq⟩ := hx'.2
      rw [liftB_eq _ _ (ContinuousMap.const _ q) fun w ↦ hq.trans
        (hHa ⟨x, hx'.1⟩ hx (e w)).symm]
      exact cQ₀ q
    · simp only [T, dif_neg hx']
  let push : ∀ {n : ℕ} (ξ : SingularSimplex X n), range ξ ⊆ U → SingularSimplex X n :=
    fun ξ hξ ↦ ⟨fun w ↦ H (1, ⟨ξ w, hξ ⟨w, rfl⟩⟩), by fun_prop⟩
  have hpush : ∀ {n} (ξ : SingularSimplex X n) hξ, range (push ξ hξ) ⊆ range a :=
    fun ξ hξ ↦ range_subset_iff.2 fun _ ↦ hH₁ _
  let endVal : SingularSimplex X 1 → A := fun ξ ↦
    T (ξ (stdSimplex.vertex 0)) - T (ξ (stdSimplex.vertex 1))
  let fU : ∀ ξ : SingularSimplex X 1, range ξ ⊆ U → A := fun ξ hξ ↦
    fP.1 (liftA (push ξ hξ) (hpush ξ hξ)) + endVal ξ
  -- inside the second piece the two formulas agree
  have key : ∀ (ξ : SingularSimplex X 1) (hξ : range ξ ⊆ U) (hξb : range ξ ⊆ range b),
      fU ξ hξ = fQ.1 (liftB ξ hξb) := by
    intro ξ hξ hξb
    let τ : C(I, X) := ξ.comp (e.symm : C(I, stdSimplex ℝ (Fin 2)))
    have hτ : ∀ v, (τ v : X) ∈ U ∧ τ v ∈ range b := fun v ↦ ⟨hξ ⟨_, rfl⟩, hξb ⟨_, rfl⟩⟩
    let G : C(I × I, Q) :=
      ⟨fun q ↦ hb.isEmbedding.toHomeomorph.symm
          ⟨H (q.1, ⟨τ q.2, (hτ q.2).1⟩), hHb _ (hτ q.2).2 _⟩,
        hb.isEmbedding.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
    have hG : ∀ q, b (G q) = H (q.1, ⟨τ q.2, (hτ q.2).1⟩) := fun q ↦
      congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply
        ⟨H (q.1, ⟨τ q.2, (hτ q.2).1⟩), hHb _ (hτ q.2).2 _⟩)
    let s₀ : Path ((0 : I), (0 : I)) (1, 0) :=
      { toFun := fun u ↦ (u, 0), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    let t₁ : Path ((1 : I), (0 : I)) (1, 1) :=
      { toFun := fun v ↦ (1, v), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    let t₀ : Path ((0 : I), (0 : I)) (0, 1) :=
      { toFun := fun v ↦ (0, v), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    let s₁ : Path ((0 : I), (1 : I)) (1, 1) :=
      { toFun := fun u ↦ (u, 1), continuous_toFun := by fun_prop, source' := rfl, target' := rfl }
    have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have hsq := apply_pathSimplex_homotopic fQ
      ((SimplyConnectedSpace.paths_homotopic (s₀.trans t₁) (t₀.trans s₁)).map G)
    rw [Path.map_trans, Path.map_trans, apply_pathSimplex_trans, apply_pathSimplex_trans] at hsq
    have hξe : ∀ w, τ (e w) = ξ w := fun w ↦ congrArg ξ (e.symm_apply_apply w)
    have e₀ : ξ (stdSimplex.vertex 0) = τ 0 := by
      rw [← hξe, show e (stdSimplex.vertex 0) = 0 from stdSimplexHomeomorphUnitInterval_zero]
    have e₁ : ξ (stdSimplex.vertex 1) = τ 1 := by
      rw [← hξe, show e (stdSimplex.vertex 1) = 1 from stdSimplexHomeomorphUnitInterval_one]
    have hend : ∀ v, T (τ v) = fQ.1 (⟨fun w ↦ G (e w, v), by fun_prop⟩ : SingularSimplex Q 1) :=
      fun v ↦ by
        simp only [T, dif_pos (hτ v)]
        exact congrArg fQ.1 (liftB_eq _ _ _ fun w ↦ hG _)
    have h₀ : liftB ξ hξb = Hurewicz.pathSimplex (t₀.map G.continuous) :=
      liftB_eq _ _ _ fun w ↦ ((hG _).trans (hH₀ _)).trans (hξe w)
    -- the pushed simplex runs in the seam
    have hpb : ∀ w, push ξ hξ w ∈ range a ∩ range b := fun w ↦
      ⟨hH₁ _, hHb _ (hξb ⟨w, rfl⟩) _⟩
    have hkr : ∀ w, hb.isEmbedding.toHomeomorph.symm ⟨push ξ hξ w, (hpb w).2⟩ ∈ range k :=
      fun w ↦ by
        obtain ⟨r, hr⟩ := hseam (hpb w)
        exact ⟨r, (hb.isEmbedding.toHomeomorph.symm_apply_eq.2
          (Subtype.ext (hr.symm.trans (hik r)))).symm⟩
    let ρ : SingularSimplex R 1 :=
      ⟨fun w ↦ hk.toHomeomorph.symm ⟨_, hkr w⟩, hk.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk (hb.isEmbedding.toHomeomorph.symm.continuous.comp
          ((push ξ hξ).continuous.subtype_mk _)) _)⟩
    have hρ : ∀ w, b (k (ρ w)) = push ξ hξ w := fun w ↦ by
      have h1 : k (ρ w) = hb.isEmbedding.toHomeomorph.symm ⟨push ξ hξ w, (hpb w).2⟩ :=
        congrArg Subtype.val (hk.toHomeomorph.apply_symm_apply ⟨_, hkr w⟩)
      rw [h1]
      exact congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, (hpb w).2⟩)
    have hP : fP.1 (liftA (push ξ hξ) (hpush ξ hξ)) =
        fQ.1 (Hurewicz.pathSimplex (t₁.map G.continuous)) := by
      rw [liftA_eq _ _ (i.comp ρ) fun w ↦ (hik _).trans (hρ w), hfR]
      refine congrArg fQ.1 (ContinuousMap.ext fun w ↦ hb.injective ?_)
      refine (hρ w).trans (Eq.trans ?_ (hG _).symm)
      exact congrArg (fun u : U ↦ H (1, u)) (Subtype.ext (hξe w).symm)
    show _ + (T (ξ (stdSimplex.vertex 0)) - T (ξ (stdSimplex.vertex 1))) = _
    rw [hP, e₀, e₁, hend, hend, h₀]
    have hs₀ : Hurewicz.pathSimplex (s₀.map G.continuous) =
        ⟨fun w ↦ G (e w, 0), by fun_prop⟩ := ContinuousMap.ext fun _ ↦ rfl
    have hs₁ : Hurewicz.pathSimplex (s₁.map G.continuous) =
        ⟨fun w ↦ G (e w, 1), by fun_prop⟩ := ContinuousMap.ext fun _ ↦ rfl
    rw [hs₀, hs₁] at hsq
    linear_combination (norm := abel) hsq
  -- the cocycle
  let V : Bool → Set X := fun c ↦ cond c U (range a)ᶜ
  have hVo : ∀ c, IsOpen (V c) := fun c ↦ by
    cases c
    exacts [ha.isClosed_range.isOpen_compl, hU]
  have hVc : ∀ x, ∃ c, x ∈ V c := fun x ↦ (em (x ∈ range a)).elim
    (fun hx ↦ ⟨true, haU hx⟩) fun hx ↦ ⟨false, hx⟩
  let f : SingularSimplex X 1 → A := fun ξ ↦ if hξ : range ξ ⊆ U then fU ξ hξ else
    if hξb : range ξ ⊆ range b then fQ.1 (liftB ξ hξb) else 0
  have hf : ∀ ξ : SingularSimplex X 2, (∃ c, range ξ ⊆ V c) →
      singularCoboundary X A 1 f ξ = 0 := by
    rintro ξ ⟨(_ | _), hξ⟩
    · have hξb : range ξ ⊆ range b := fun x hx ↦ hUb x (hξ hx)
      have hface : ∀ j, f (ξ.face j) = fQ.1 ((liftB ξ hξb).face j) := fun j ↦ by
        have hjb : range (ξ.face j) ⊆ range b := range_subset_iff.2 fun w ↦ hξb ⟨_, rfl⟩
        have hl : liftB (ξ.face j) hjb = (liftB ξ hξb).face j := rfl
        simp only [f]
        split_ifs with hjU
        · rw [key _ hjU hjb, hl]
        · rw [hl]
      show ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • f (ξ.face j) = 0
      simp only [hface]
      exact congrFun fQ.2.2 (liftB ξ hξb)
    · have hface : ∀ j, range (ξ.face j) ⊆ U := fun j ↦ range_subset_iff.2 fun w ↦ hξ ⟨_, rfl⟩
      have hz := congrFun fP.2.2 (liftA (push ξ hξ) (hpush ξ hξ))
      have hl : ∀ j, liftA (push (ξ.face j) (hface j)) (hpush _ (hface j)) =
          (liftA (push ξ hξ) (hpush ξ hξ)).face j := fun _ ↦ rfl
      show ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • f (ξ.face j) = 0
      simp only [f, dif_pos (hface _), fU, hl, smul_add, Finset.sum_add_distrib]
      rw [show (∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • fP.1 ((liftA (push ξ hξ) (hpush ξ hξ)).face j))
        = 0 from hz, zero_add]
      simp [endVal, Fin.sum_univ_three, SingularSimplex.face, stdSimplex.map_vertex,
        show Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 from rfl]
  obtain ⟨F, hF, hFf⟩ := exists_cocycle_eq_on_small hVo hVc f hf
  have hFs : F ∈ relativeCochains X A s 1 := fun ξ hξ ↦ by
    have hsub := hs (range ξ) hξ (isPreconnected_range ξ.continuous)
    rw [show ξ = ContinuousMap.const _ (ξ (stdSimplex.vertex 0)) from
      ContinuousMap.ext fun w ↦ hsub ⟨w, rfl⟩ ⟨_, rfl⟩]
    exact apply_const_eq_zero hF _
  refine ⟨mk ⟨F, hFs, hF⟩, ?_, ?_⟩
  · rw [map_mk]
    refine congrArg mk (Subtype.ext (funext fun ξ ↦ ?_))
    have hξU : range (a.comp ξ) ⊆ U := range_subset_iff.2 fun w ↦ haU ⟨_, rfl⟩
    show F (a.comp ξ) = fP.1 ξ
    rw [hFf _ ⟨true, hξU⟩]
    simp only [f, dif_pos hξU, fU, endVal]
    rw [hTa ((a.comp ξ) _) ⟨_, rfl⟩, hTa ((a.comp ξ) _) ⟨_, rfl⟩, sub_zero, add_zero]
    exact congrArg fP.1 (liftA_eq _ _ ξ fun w ↦ (hHa ⟨a (ξ w), haU ⟨_, rfl⟩⟩ ⟨_, rfl⟩ 1).symm)
  · rw [map_mk]
    refine congrArg mk (Subtype.ext (eq_of_eq_on_small (U := fun c ↦ b ⁻¹' V c)
      (fun c ↦ (hVo c).preimage b.continuous) (fun q ↦ hVc (b q))
      ((cochainPullback_coboundary b 1 F).symm.trans (by rw [hF, map_zero])) fQ.2.2 fun ξ hξ ↦ ?_))
    obtain ⟨c, hc⟩ := hξ
    have hξc : range (b.comp ξ) ⊆ V c := range_subset_iff.2 fun w ↦ hc ⟨w, rfl⟩
    have hξb : range (b.comp ξ) ⊆ range b := range_subset_iff.2 fun w ↦ ⟨_, rfl⟩
    have hl : liftB (b.comp ξ) hξb = ξ := liftB_eq _ _ ξ fun _ ↦ rfl
    show F (b.comp ξ) = fQ.1 ξ
    rw [hFf _ ⟨c, hξc⟩]
    simp only [f]
    split_ifs with hξU
    · rw [key _ hξU hξb, hl]
    · rw [hl]

end Canon.RelativeCohomologyOne

end
