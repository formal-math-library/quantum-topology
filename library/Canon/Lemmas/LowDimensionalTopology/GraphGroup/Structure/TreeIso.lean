/-
An equivariant isomorphism of trees gives an isomorphism of graphs of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Iso.Basic
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Realisation

/-!
# Disassembly of an equivariant isomorphism of trees

When two graphs of groups are realised by groups acting on graphs, an isomorphism of the groups
and an equivariant isomorphism of the graphs give an isomorphism of the graphs of groups: the
vertices and darts correspond by the orbits, the isomorphism of two vertex groups is the given
one followed by a conjugation, and the conjugating elements of the darts come from the edges.

## Main results

* `LowDimensionalTopology.GraphGroup.Realisation.exists_iso`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup.Realisation

universe u w w'

variable {K K' O O' : Type u} [_root_.Group K] [_root_.Group K'] [_root_.Group O]
  [_root_.Group O'] {V V' D D' : Type} {X : Type w} {X' : Type w'} [MulAction O X] [MulAction O' X']
  {Γ : GraphGroup K V D} {Γ' : GraphGroup K' V' D'} {T : SimpleGraph X} {T' : SimpleGraph X'}

/-- Equal elements at equal vertices have equal images. -/
theorem incl_congr (R : Realisation Γ O T) {v w : V} (hvw : v = w) {a : Γ.grp v} {b : Γ.grp w}
    (hab : (a : K) = b) : R.incl v a = R.incl w b := by
  subst hvw
  rw [Subtype.ext hab]

variable (R : Realisation Γ O T) (R' : Realisation Γ' O' T')

/-- The isomorphism of two vertex groups whose positions correspond up to an element. -/
theorem exists_grpEquiv (e : O ≃* O') (σ : X ≃ X') (hσ : ∀ (g : O) x, σ (g • x) = e g • σ x)
    (v : V) (w : V') (h : O') (hvw : σ (R.pos v) = h • R'.pos w) :
    ∃ f : Γ.grp v ≃* Γ'.grp w, ∀ a, R'.incl w (f a) = h⁻¹ * e (R.incl v a) * h := by
  have hto : ∀ a, ∃ b, R'.incl w b = h⁻¹ * e (R.incl v a) * h := fun a => R'.exists_incl_eq <| by
    rw [mul_smul, mul_smul, ← hvw, ← hσ, R.incl_smul, hvw, inv_smul_smul]
  choose f hf using hto
  have hmul : ∀ a b, f (a * b) = f a * f b := fun a b => R'.incl_injective w <| by
    rw [map_mul, hf, hf, hf, map_mul, map_mul]
    group
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f hmul)
    ⟨fun a b hab => ?_, fun b => ?_⟩, hf⟩
  · refine R.incl_injective v (e.injective ?_)
    have := congrArg (R'.incl w) hab
    rw [MonoidHom.mk'_apply, hf, hf] at this
    exact mul_left_cancel (mul_right_cancel this)
  · obtain ⟨a, ha⟩ := R.exists_incl_eq (v := v) (g := e.symm (h * R'.incl w b * h⁻¹)) <|
      σ.injective <| by
        rw [hσ, e.apply_symm_apply, hvw, mul_smul, mul_smul, inv_smul_smul, R'.incl_smul]
    refine ⟨a, R'.incl_injective w ?_⟩
    rw [MonoidHom.mk'_apply, hf, ha, e.apply_symm_apply]
    group

/-- **Disassembly.** -/
theorem exists_iso (hadj' : ∀ (g : O') {x y : X'}, T'.Adj x y → T'.Adj (g • x) (g • y))
    (e : O ≃* O') (σ : X ≃ X') (hσ : ∀ (g : O) x, σ (g • x) = e g • σ x)
    (hσadj : ∀ x y, T'.Adj (σ x) (σ y) ↔ T.Adj x y) :
    ∃ (I : Iso Γ Γ') (h : V → O'),
      (∀ v, σ (R.pos v) = h v • R'.pos (I.vertexEquiv v)) ∧
      (∀ v a, R'.incl _ (I.grpEquiv v a) = (h v)⁻¹ * e (R.incl v a) * h v) ∧
      ∀ d, (h (Γ.src d))⁻¹ * e (R.elem d) * h (Γ.tgt d) =
        R'.incl _ (I.conjAt d) * R'.elem (I.dartEquiv d) *
          (R'.incl _ (I.conjAt (Γ.rev d)))⁻¹ := by
  classical
  choose vm h hpos using fun v => R'.pos_cover (σ (R.pos v))
  replace hpos : ∀ v, σ (R.pos v) = h v • R'.pos (vm v) := fun v => (hpos v).symm
  have vm_bij : Function.Bijective vm := by
    refine ⟨fun v w hvw => ?_, fun v' => ?_⟩
    · refine R.pos_inj v w (e.symm (h w * (h v)⁻¹)) (σ.injective ?_)
      rw [hσ, e.apply_symm_apply, hpos, hpos, mul_smul, inv_smul_smul, hvw]
    · obtain ⟨v, g, hg⟩ := R.pos_cover (σ.symm (R'.pos v'))
      refine ⟨v, R'.pos_inj _ _ (e g * h v) ?_⟩
      rw [mul_smul, ← hpos, ← hσ, hg, σ.apply_symm_apply]
  choose f hf using fun v => exists_grpEquiv R R' e σ hσ v (vm v) (h v) (hpos v)
  -- the image of a dart, seen from the position of the image of its start
  let γ : D → O' := fun d => (h (Γ.src d))⁻¹ * e (R.elem d) * h (Γ.tgt d)
  have hγpos : ∀ d, γ d • R'.pos (vm (Γ.tgt d)) =
      (h (Γ.src d))⁻¹ • σ (R.elem d • R.pos (Γ.tgt d)) := fun d => by
    rw [hσ, hpos]; simp only [γ, mul_smul]
  have hγrev : ∀ d, γ (Γ.rev d) = (γ d)⁻¹ := fun d => by
    simp only [γ, R.elem_rev, map_inv, Γ.tgt_rev, Γ.src_rev]
    group
  have hγadj : ∀ d, T'.Adj (R'.pos (vm (Γ.src d))) (γ d • R'.pos (vm (Γ.tgt d))) := fun d => by
    have := hadj' (h (Γ.src d))⁻¹ ((hσadj _ _).2 (R.adj d))
    rwa [hpos, inv_smul_smul, ← hγpos] at this
  choose dm hdm c hc hcx using fun d => R'.dart_cover _ _ (hγadj d)
  have hdmtgt : ∀ d, Γ'.tgt (dm d) = vm (Γ.tgt d) := fun d =>
    R'.pos_inj _ _ ((γ d)⁻¹ * c d * R'.elem (dm d)) <| by
      rw [mul_smul, mul_smul, hcx, inv_smul_smul]
  choose u hu using fun d => R'.exists_incl_eq
    (v := vm (Γ.tgt d)) (g := (R'.elem (dm d))⁻¹ * (c d)⁻¹ * γ d) <| by
      rw [mul_smul, mul_smul, ← hcx d, inv_smul_smul, inv_smul_smul, hdmtgt]
  choose cg hcg using fun d => R'.exists_incl_eq (hc d)
  have hfac : ∀ d, γ d = R'.incl _ (cg d) * R'.elem (dm d) * R'.incl _ (u d) := fun d => by
    rw [hcg, hu]; group
  have hfixu : ∀ d, R'.incl _ (u d) • R'.pos (vm (Γ.tgt d)) = R'.pos (vm (Γ.tgt d)) :=
    fun d => R'.incl_smul _ _
  have dm_rev : ∀ d, dm (Γ.rev d) = Γ'.rev (dm d) := fun d => by
    refine R'.dart_inj _ _ (R'.incl _ (u d) * c (Γ.rev d))
      (by rw [hdm, Γ.src_rev, Γ'.src_rev, hdmtgt]) ?_ ?_
    · rw [hdm, mul_smul, hc]
      exact hfixu d
    · rw [← mul_smul, mul_assoc (R'.incl _ (u d)), mul_smul (R'.incl _ (u d)), mul_smul, hcx,
        Γ.tgt_rev, hγrev, Γ'.tgt_rev, R'.elem_rev, hdm, hfac]
      simp only [mul_inv_rev, mul_smul, smul_inv_smul]
      rw [hcg, inv_smul_eq_iff.2 (hc d).symm]
  have dm_bij : Function.Bijective dm := by
    refine ⟨fun d d₂ hd => ?_, fun d' => ?_⟩
    · have hs : Γ.src d = Γ.src d₂ := vm_bij.injective (by rw [← hdm, ← hdm, hd])
      refine R.dart_inj d d₂ (e.symm (h (Γ.src d) * (c d₂ * (c d)⁻¹) * (h (Γ.src d))⁻¹)) hs ?_ ?_
      · refine σ.injective ?_
        rw [hσ, e.apply_symm_apply, hpos]
        simp only [mul_smul, inv_smul_smul]
        rw [inv_smul_eq_iff.2 (hc d).symm]
        congr 1
        rw [hs]
        exact hc d₂
      · refine σ.injective ?_
        have h1 : σ (R.elem d • R.pos (Γ.tgt d)) =
            h (Γ.src d) • c d • R'.elem (dm d) • R'.pos (Γ'.tgt (dm d)) := by
          rw [hcx, hγpos, smul_inv_smul]
        have h2 : σ (R.elem d₂ • R.pos (Γ.tgt d₂)) =
            h (Γ.src d₂) • c d₂ • R'.elem (dm d₂) • R'.pos (Γ'.tgt (dm d₂)) := by
          rw [hcx, hγpos, smul_inv_smul]
        rw [hσ, e.apply_symm_apply, h1, h2]
        simp only [mul_smul, inv_smul_smul, hd, hs]
    · obtain ⟨s, hs⟩ := vm_bij.surjective (Γ'.src d')
      set y := h s • R'.elem d' • R'.pos (Γ'.tgt d') with hy
      have hadjy : T.Adj (R.pos s) (σ.symm y) := by
        rw [← hσadj, σ.apply_symm_apply, hpos, hs]
        exact hadj' _ (R'.adj d')
      obtain ⟨d, hd, g, hg, hgx⟩ := R.dart_cover s _ hadjy
      subst hd
      refine ⟨d, R'.dart_inj _ _ ((h (Γ.src d))⁻¹ * e g * h (Γ.src d) * c d)
        ((hdm d).trans hs) ?_ ?_⟩
      · rw [hdm, mul_smul, hc, mul_smul, mul_smul, ← hpos, ← hσ, hg, hpos, inv_smul_smul]
      · rw [← mul_smul, mul_assoc _ (c d), mul_smul, mul_smul (c d), hcx, hγpos, mul_smul,
          mul_smul, smul_inv_smul, ← hσ, hgx, σ.apply_symm_apply, hy, inv_smul_smul]
  -- conjugating elements, chosen at one dart of each pair of opposites
  let first : D → Prop := fun d => WellOrderingRel d (Γ.rev d)
  have hfirst : ∀ d, ¬ first d → first (Γ.rev d) := fun d hd => by
    rcases trichotomous_of WellOrderingRel d (Γ.rev d) with h1 | h1 | h1
    · exact absurd h1 hd
    · exact absurd h1.symm (Γ.rev_ne d)
    · simpa [first, Γ.rev_rev] using h1
  have hfirst' : ∀ d, first d → ¬ first (Γ.rev d) := fun d hd hd' => by
    simp only [first, Γ.rev_rev] at hd'
    exact asymm_of WellOrderingRel hd hd'
  let κ : D → K' := fun d => if first d then (cg d : K') else ((u (Γ.rev d) : K'))⁻¹
  have κ_mem : ∀ d, κ d ∈ Γ'.grp (vm (Γ.src d)) := fun d => by
    simp only [κ]
    split
    · exact (cg d).2
    · exact inv_mem ((congrArg (fun v => Γ'.grp (vm v)) (Γ.tgt_rev d)).le (u (Γ.rev d)).2)
  have hu' : ∀ d, (u (Γ.rev (Γ.rev d)) : K') = u d := fun d =>
    congrArg (fun d => (u d : K')) (Γ.rev_rev d)
  have key : ∀ d, γ d = R'.incl _ ⟨κ d, κ_mem d⟩ * R'.elem (dm d) *
      (R'.incl _ ⟨κ (Γ.rev d), κ_mem (Γ.rev d)⟩)⁻¹ := fun d => by
    by_cases hd : first d
    · have h1 : R'.incl _ ⟨κ d, κ_mem d⟩ = R'.incl _ (cg d) :=
        incl_congr R' rfl (by simp [κ, hd])
      have h2 : R'.incl _ ⟨κ (Γ.rev d), κ_mem (Γ.rev d)⟩ = R'.incl _ (u d)⁻¹ :=
        incl_congr R' (by rw [Γ.src_rev]) (by simp [κ, hfirst' d hd, hu'])
      rw [h1, h2, map_inv, inv_inv, hfac]
    · have h1 : R'.incl _ ⟨κ d, κ_mem d⟩ = R'.incl _ (u (Γ.rev d))⁻¹ :=
        incl_congr R' (by rw [Γ.tgt_rev]) (by simp [κ, hd])
      have h2 : R'.incl _ ⟨κ (Γ.rev d), κ_mem (Γ.rev d)⟩ = R'.incl _ (cg (Γ.rev d)) :=
        incl_congr R' rfl (by simp [κ, hfirst d hd])
      rw [h1, h2, ← inv_inv (γ d), ← hγrev, hfac, dm_rev, R'.elem_rev, map_inv]
      group
  have hmatch : ∀ d (a : Γ.grp (Γ.src d)), ∃ hb : (κ d)⁻¹ * (f _ a : K') * κ d ∈
        Γ'.grp (Γ'.src (dm d)),
      R'.incl _ ⟨_, hb⟩ = (R'.incl _ ⟨κ d, κ_mem d⟩)⁻¹ * R'.incl _ (f _ a) *
        R'.incl _ ⟨κ d, κ_mem d⟩ := fun d a => by
    have hb : (κ d)⁻¹ * (f _ a : K') * κ d ∈ Γ'.grp (vm (Γ.src d)) :=
      mul_mem (mul_mem (inv_mem (κ_mem d)) (f _ a).2) (κ_mem d)
    refine ⟨(congrArg Γ'.grp (hdm d)).symm.le hb, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact incl_congr R' (hdm d) rfl
  have hedge : ∀ d (a : Γ.grp (Γ.src d)), (a : K) ∈ Γ.edge d ↔
      (κ d)⁻¹ * (f _ a : K') * κ d ∈ Γ'.edge (dm d) := fun d a => by
    obtain ⟨hb, hbe⟩ := hmatch d a
    have h2 := R'.edge_iff (dm d) ⟨_, hb⟩
    rw [hbe] at h2
    refine (R.edge_iff d a).trans (Iff.trans ?_ h2.symm)
    have hK : R'.incl (vm (Γ.src (Γ.rev d))) ⟨κ (Γ.rev d), κ_mem (Γ.rev d)⟩ •
        R'.pos (vm (Γ.tgt d)) = R'.pos (vm (Γ.tgt d)) := R'.incl_smul _ _
    rw [← σ.injective.eq_iff, hσ, ← smul_left_cancel_iff (h (Γ.src d))⁻¹, ← hγpos,
      show σ (R.elem d • R.pos (Γ.tgt d)) = h (Γ.src d) • γ d • R'.pos (vm (Γ.tgt d)) by
        rw [hγpos, smul_inv_smul],
      ← mul_smul (e _), ← mul_smul _ (e _ * _), ← mul_assoc, ← hf, key d, hdmtgt d]
    simp only [mul_smul, inv_smul_eq_iff.2 hK.symm]
    exact inv_smul_eq_iff.symm
  refine ⟨{ vertexEquiv := Equiv.ofBijective vm vm_bij
            dartEquiv := Equiv.ofBijective dm dm_bij
            src_eq := hdm
            rev_eq := fun d => (dm_rev d).symm
            grpEquiv := f
            conj := κ
            conj_mem := κ_mem
            edge_iff := hedge
            tr_eq := fun d a ha => ?_ }, h, hpos, hf, key⟩
  obtain ⟨hb, hbe⟩ := hmatch d ⟨a, Γ.edge_le d ha⟩
  have hb' := (hedge d ⟨a, Γ.edge_le d ha⟩).1 ha
  set r : Γ'.grp (vm (Γ.tgt d)) := ⟨κ (Γ.rev d),
    (congrArg (fun v => Γ'.grp (vm v)) (Γ.src_rev d)).le (κ_mem (Γ.rev d))⟩
  set b : Γ'.grp (vm (Γ.tgt d)) := ⟨Γ'.tr (dm d) _,
    (congrArg Γ'.grp (hdmtgt d)).le (Γ'.tr_mem_grp hb')⟩
  suffices f _ ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩ = r * b * r⁻¹ from congrArg Subtype.val this
  refine R'.incl_injective _ ?_
  have hb2 : R'.incl _ b = (R'.elem (dm d))⁻¹ * R'.incl _ ⟨_, hb⟩ * R'.elem (dm d) := by
    rw [← R'.tr_eq (dm d) _ hb']
    exact incl_congr R' (hdmtgt d).symm rfl
  have hr2 : R'.incl _ r = R'.incl _ ⟨κ (Γ.rev d), κ_mem (Γ.rev d)⟩ :=
    incl_congr R' (by rw [Γ.src_rev]) rfl
  have hγ : (h (Γ.tgt d))⁻¹ * e ((R.elem d)⁻¹) = (γ d)⁻¹ * (h (Γ.src d))⁻¹ := by
    simp only [γ, map_inv]; group
  rw [hf, R.tr_eq d a ha, map_mul, map_mul, map_mul, map_mul, map_inv (R'.incl _), hb2, hbe,
    hr2, hf]
  calc (h (Γ.tgt d))⁻¹ * (e (R.elem d)⁻¹ * e (R.incl _ ⟨a, Γ.edge_le d ha⟩) * e (R.elem d)) *
        h (Γ.tgt d)
      = ((h (Γ.tgt d))⁻¹ * e (R.elem d)⁻¹) * e (R.incl _ ⟨a, Γ.edge_le d ha⟩) *
          (h (Γ.src d) * γ d) := by simp only [γ]; group
    _ = _ := by rw [hγ, key d]; group

end LowDimensionalTopology.GraphGroup.Realisation
