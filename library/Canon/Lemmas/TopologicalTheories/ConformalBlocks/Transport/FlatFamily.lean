/-
Covariantly constant vacua on the curves based at a frame.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Propagation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Regular
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Subframe
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Propagation

/-!
# Flat families on based curves

A flat family at a frame gives each curve based there a vacuum, which depends on the germs alone
and is covariantly constant along based paths.  As the based curves have no holes, every vacuum of
one of them lies in one and only one flat family, when parallel transport exists, is unique, and
is flat over squares.  Propagation of vacua matches the flat families of a frame with those of a
subframe.

## Main definitions

* `FarTopology.ConformalBlocks.HasParallelTransport`: parallel transport of vacua.
* `FarTopology.ConformalBlocks.IsFlatFamily`: flat families at a frame.
* `FarTopology.ConformalBlocks.IsRestriction`: families matched by propagation.

## Main results

* `FarTopology.ConformalBlocks.IsFlatFamily.exists_through` and
  `FarTopology.ConformalBlocks.IsFlatFamily.eq_of_apply`: flat families and vacua correspond.
* `FarTopology.ConformalBlocks.IsRestriction.of_apply`: restriction is checked at one curve.
-/

open BordismB CFT Complex Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

open PointedCurve (Frame IsBasedAt IsSmoothPath IsSmoothFamily IsSubframe)

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {l : S.points → Weight N K}
  {m m' m'' : ℕ}

/-- **Parallel transport of vacua**: along every smooth path a vacuum at one time extends to one
and only one covariantly constant family of vacua, and over a smooth family on the plane
covariant constancy in the second parameter carries covariant constancy in the first from one
value of the second to all. -/
structure HasParallelTransport (hN : 2 ≤ N) (l : S.points → Weight N K) : Prop where
  /-- Covariantly constant families exist. -/
  exists_horizontal : ∀ {m : ℕ} {c : ℝ → PointedCurve S m}, IsSmoothPath c → ∀ (t₀ : ℝ) v,
    v ∈ vacua hN (c t₀) l → ∃ Φ : ℝ → Module.Dual ℂ (StateSpace hN l m), Φ t₀ = v ∧
      (∀ t, Φ t ∈ vacua hN (c t) l) ∧ IsHorizontal hN c l Φ
  /-- They are unique. -/
  eq_of_horizontal : ∀ {m : ℕ} {c : ℝ → PointedCurve S m}, IsSmoothPath c →
    ∀ {Φ Ψ : ℝ → Module.Dual ℂ (StateSpace hN l m)}, (∀ t, Φ t ∈ vacua hN (c t) l) →
      IsHorizontal hN c l Φ → (∀ t, Ψ t ∈ vacua hN (c t) l) → IsHorizontal hN c l Ψ →
        ∀ {t₀ : ℝ}, Φ t₀ = Ψ t₀ → ∀ t, Φ t = Ψ t
  /-- They are flat over squares. -/
  horizontal_square : ∀ {m : ℕ} {H : ℝ × ℝ → PointedCurve S m}, IsSmoothFamily H →
    ∀ {Φ : ℝ × ℝ → Module.Dual ℂ (StateSpace hN l m)}, (∀ p, Φ p ∈ vacua hN (H p) l) →
      (∀ s, IsHorizontal hN (fun t => H (s, t)) l fun t => Φ (s, t)) →
        ∀ {t₀ : ℝ}, IsHorizontal hN (fun s => H (s, t₀)) l (fun s => Φ (s, t₀)) →
          ∀ t, IsHorizontal hN (fun s => H (s, t)) l fun s => Φ (s, t)

/-- Curves with the same germs have the same vacua. -/
theorem vacua_eq_of_isExtension {c c' : PointedCurve S m}
    (h : IsExtension (Embedding.refl _) c c') : vacua hN c l = vacua hN c' l := by
  have key : ∀ {a b : PointedCurve S m}, IsExtension (Embedding.refl _) a b →
      vacua hN b l ≤ vacua hN a l := fun {a b} hab Φ hΦ => by
    obtain ⟨e, he⟩ := exists_vacua_equiv_isPropagation hN hab (l := l)
    rw [← (he ⟨Φ, hΦ⟩).eq_left (IsPropagation.refl hN l Φ)]
    exact (e ⟨Φ, hΦ⟩).2
  exact le_antisymm (key h.symm) (key h)

/-- A vacuum of an extension propagates from one of the curve. -/
theorem IsExtension.exists_isPropagation_left {j : Fin m ↪ Fin m'} {c : PointedCurve S m}
    {c' : PointedCurve S m'} (h : IsExtension j c c') {Φ' : Module.Dual ℂ (StateSpace hN l m')}
    (hΦ' : Φ' ∈ vacua hN c' l) :
    ∃ Φ ∈ vacua hN c l, IsPropagation hN j l Φ Φ' := by
  obtain ⟨e, he⟩ := exists_vacua_equiv_isPropagation hN h (l := l)
  exact ⟨_, (e ⟨Φ', hΦ'⟩).2, he ⟨Φ', hΦ'⟩⟩

/-- A vacuum of a curve propagates to one of an extension. -/
theorem IsExtension.exists_isPropagation_right {j : Fin m ↪ Fin m'} {c : PointedCurve S m}
    {c' : PointedCurve S m'} (h : IsExtension j c c') {Φ : Module.Dual ℂ (StateSpace hN l m)}
    (hΦ : Φ ∈ vacua hN c l) :
    ∃ Φ' ∈ vacua hN c' l, IsPropagation hN j l Φ Φ' := by
  obtain ⟨e, he⟩ := exists_vacua_equiv_isPropagation hN h (l := l)
  have h' := he (e.symm ⟨Φ, hΦ⟩)
  rw [e.apply_symm_apply] at h'
  exact ⟨_, (e.symm ⟨Φ, hΦ⟩).2, h'⟩

/-- Covariant constancy only depends on the germs. -/
theorem IsHorizontal.congr_isExtension {c c' : ℝ → PointedCurve S m}
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)} (h : IsHorizontal hN c l Φ)
    (hc : IsSmoothPath c) (hc' : IsSmoothPath c')
    (he : ∀ t, IsExtension (Embedding.refl _) (c t) (c' t)) : IsHorizontal hN c' l Φ :=
  h.of_isPropagation hc' hc (fun t => (he t).symm) (fun _ k hk => absurd ⟨k, rfl⟩ hk)
    fun t => IsPropagation.refl hN l (Φ t)

/-- A constant vacuum is covariantly constant along a path of constant germs. -/
theorem isHorizontal_const {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c)
    {b : PointedCurve S m} (hb : ∀ t, IsExtension (Embedding.refl _) b (c t))
    {w : Module.Dual ℂ (StateSpace hN l m)} (hw : w ∈ vacua hN b l) :
    IsHorizontal hN c l fun _ => w := by
  have hb' : IsSmoothPath fun _ : ℝ => b :=
    PointedCurve.isSmoothFamily_iff_isSmoothPath.1 (PointedCurve.isSmoothFamily_const b)
  refine IsHorizontal.congr_isExtension (c := fun _ => b)
    ((isHorizontal_iff hb' S.isIntegralLagrangian).2 fun t V ℓ σ hV hσ u => ?_) hb' hc hb
  rw [connectionOperator_eq_zero_of_isMotion_const hV hσ hw u]
  exact hasDerivAt_const t (w u)

/-- Along a path of constant germs covariantly constant families are constant. -/
theorem HasParallelTransport.eq_of_constant_germs (hP : HasParallelTransport hN l)
    {c : ℝ → PointedCurve S m} (hc : IsSmoothPath c) {b : PointedCurve S m}
    (hb : ∀ t, IsExtension (Embedding.refl _) b (c t))
    {Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)} (hΦ : ∀ t, Φ t ∈ vacua hN (c t) l)
    (h : IsHorizontal hN c l Φ) (s t : ℝ) : Φ s = Φ t := by
  have hw : Φ s ∈ vacua hN b l := (vacua_eq_of_isExtension (hb s)).symm ▸ hΦ s
  exact (hP.eq_of_horizontal hc hΦ h (Ψ := fun _ => Φ s)
    (fun r => vacua_eq_of_isExtension (hb r) ▸ hw) (isHorizontal_const hc hb hw)
    (t₀ := s) rfl t).symm

variable {F : Frame S m} {G : Frame S m'} {j : Fin m ↪ Fin m'}

/-- A **flat family** at a frame: vacua of the based curves which depend on the germs alone and
are covariantly constant along based paths. -/
structure IsFlatFamily (F : Frame S m)
    (ψ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)) : Prop where
  /-- The values at based curves are vacua. -/
  mem_vacua : ∀ b, b.IsBasedAt F → ψ b ∈ vacua hN b l
  /-- They depend on the germs alone. -/
  eq_of_isExtension : ∀ a b, a.IsBasedAt F → IsExtension (Embedding.refl _) a b → ψ a = ψ b
  /-- They are covariantly constant along based paths. -/
  isHorizontal : ∀ γ : ℝ → PointedCurve S m, IsSmoothPath γ → (∀ t, (γ t).IsBasedAt F) →
    IsHorizontal hN γ l fun t => ψ (γ t)

/-- A based path from the germs of one curve to those of another, with a covariantly constant
family of vacua which starts at a given one. -/
structure IsTransportPath (F : Frame S m) (b₀ : PointedCurve S m)
    (w : Module.Dual ℂ (StateSpace hN l m)) (b : PointedCurve S m)
    (γ : ℝ → PointedCurve S m) (Φ : ℝ → Module.Dual ℂ (StateSpace hN l m)) : Prop where
  /-- The path is smooth. -/
  isSmoothPath : IsSmoothPath γ
  /-- The path is based. -/
  isBasedAt : ∀ t, (γ t).IsBasedAt F
  /-- It begins with the germs of the first curve. -/
  germ_start : ∀ t ≤ 1 / 8, IsExtension (Embedding.refl _) b₀ (γ t)
  /-- It ends with the germs of the second. -/
  germ_end : ∀ t, 7 / 8 ≤ t → IsExtension (Embedding.refl _) b (γ t)
  /-- The values are vacua. -/
  mem_vacua : ∀ t, Φ t ∈ vacua hN (γ t) l
  /-- The family is covariantly constant. -/
  isHorizontal : IsHorizontal hN γ l Φ
  /-- It begins with the given vacuum. -/
  apply_zero : Φ 0 = w

variable {b₀ b : PointedCurve S m} {w : Module.Dual ℂ (StateSpace hN l m)}

/-- Every based curve is reached by a transport path. -/
theorem HasParallelTransport.exists_transportPath (hP : HasParallelTransport hN l)
    (h₀ : b₀.IsBasedAt F) (hb : b.IsBasedAt F) (hw : w ∈ vacua hN b₀ l) :
    ∃ γ Φ, IsTransportPath F b₀ w b γ Φ := by
  obtain ⟨γ, hγ, hγb, hs, he⟩ := PointedCurve.exists_based_path F h₀ hb
  obtain ⟨Φ, hΦ0, hΦ, hΦh⟩ := hP.exists_horizontal hγ 0 w
    (vacua_eq_of_isExtension (hs 0 (by norm_num)) ▸ hw)
  exact ⟨γ, Φ, hγ, hγb, hs, he, hΦ, hΦh, hΦ0⟩

/-- **The value at the end does not depend on the path.** -/
theorem IsTransportPath.eq_apply_one (hP : HasParallelTransport hN l)
    {γ₀ γ₁ : ℝ → PointedCurve S m} {Φ₀ Φ₁ : ℝ → Module.Dual ℂ (StateSpace hN l m)}
    (h₀ : IsTransportPath F b₀ w b γ₀ Φ₀) (h₁ : IsTransportPath F b₀ w b γ₁ Φ₁) :
    Φ₀ 1 = Φ₁ 1 := by
  obtain ⟨H, hH, -, hH₀, hH₁, hHe⟩ := PointedCurve.exists_based_homotopy F h₀.isSmoothPath
    h₁.isSmoothPath h₀.isBasedAt h₁.isBasedAt fun t ht => ht.elim
      (fun h => (h₀.germ_start t h.le).symm.trans (h₁.germ_start t h.le))
      fun h => (h₀.germ_end t h.le).symm.trans (h₁.germ_end t h.le)
  have hbot : ∀ s, IsExtension (Embedding.refl _) b₀ (H (s, 0)) := fun s =>
    (h₀.germ_start 0 (by norm_num)).trans (hHe s 0 (Or.inl le_rfl))
  have htop : ∀ s, IsExtension (Embedding.refl _) b (H (s, 1)) := fun s =>
    (h₀.germ_end 1 (by norm_num)).trans (hHe s 1 (Or.inr le_rfl))
  have hw : w ∈ vacua hN b₀ l := (vacua_eq_of_isExtension (h₀.germ_start 0 (by norm_num))).symm ▸
    h₀.apply_zero ▸ h₀.mem_vacua 0
  have hline : ∀ s, IsSmoothPath fun t => H (s, t) := fun s =>
    hH.isSmoothPath_comp (contDiff_const.prodMk contDiff_id)
  have hcol : ∀ t, IsSmoothPath fun s => H (s, t) := fun t =>
    hH.isSmoothPath_comp (contDiff_id.prodMk contDiff_const)
  choose Φ hΦ0 hΦ hΦh using fun s =>
    hP.exists_horizontal (hline s) 0 w (vacua_eq_of_isExtension (hbot s) ▸ hw)
  have hside : ∀ (s : ℝ) (γ : ℝ → PointedCurve S m) Ψ, IsTransportPath F b₀ w b γ Ψ →
      (∀ t, IsExtension (Embedding.refl _) (γ t) (H (s, t))) → Ψ 1 = Φ s 1 :=
    fun s γ Ψ hγ he => hP.eq_of_horizontal (hline s)
      (fun t => vacua_eq_of_isExtension (he t) ▸ hγ.mem_vacua t)
      (hγ.isHorizontal.congr_isExtension hγ.isSmoothPath (hline s) he) (hΦ s) (hΦh s)
      (t₀ := 0) (hγ.apply_zero.trans (hΦ0 s).symm) 1
  have hend : IsHorizontal hN (fun s => H (s, 1)) l fun s => Φ s 1 :=
    hP.horizontal_square hH (Φ := fun p => Φ p.1 p.2) (fun p => hΦ p.1 p.2) hΦh (t₀ := 0)
      (by simp only [hΦ0]; exact isHorizontal_const (hcol 0) hbot hw) 1
  rw [hside 0 γ₀ Φ₀ h₀ hH₀, hside 1 γ₁ Φ₁ h₁ hH₁]
  exact hP.eq_of_constant_germs (hcol 1) htop (fun s => hΦ s 1) hend 0 1

namespace IsFlatFamily

/-- **Every vacuum of a based curve lies in a flat family.** -/
theorem exists_through (hP : HasParallelTransport hN l) (h₀ : b₀.IsBasedAt F)
    (hw : w ∈ vacua hN b₀ l) :
    ∃ ψ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m),
      IsFlatFamily F ψ ∧ ψ b₀ = w := by
  classical
  let ψ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m) := fun b =>
    if h : ∃ γ Φ, IsTransportPath F b₀ w b γ Φ then h.choose_spec.choose 1 else 0
  have hval : ∀ b γ Φ, IsTransportPath F b₀ w b γ Φ → ψ b = Φ 1 := fun b γ Φ h => by
    have hex : ∃ γ Φ, IsTransportPath F b₀ w b γ Φ := ⟨γ, Φ, h⟩
    exact (dif_pos hex).trans (hex.choose_spec.choose_spec.eq_apply_one hP h)
  refine ⟨ψ, ⟨fun b hb => ?_, fun a b ha hab => ?_, fun γ hγ hγb => ?_⟩, ?_⟩
  · obtain ⟨γ, Φ, h⟩ := hP.exists_transportPath h₀ hb hw
    rw [hval b γ Φ h, vacua_eq_of_isExtension (h.germ_end 1 (by norm_num))]
    exact h.mem_vacua 1
  · obtain ⟨γ, Φ, h⟩ := hP.exists_transportPath h₀ ha hw
    exact (hval a γ Φ h).trans (hval b γ Φ { h with
      germ_end := fun t ht => hab.symm.trans (h.germ_end t ht) }).symm
  · let r : ℝ × ℝ → ℝ := fun p => interpolationStep p.2
    obtain ⟨H, hH, hHb, hK⟩ := PointedCurve.exists_based_interpolation F
      (c₀ := fun _ : ℝ × ℝ => b₀) (c₁ := fun p : ℝ × ℝ => γ p.1)
      (PointedCurve.isSmoothFamily_const b₀)
      ((PointedCurve.isSmoothFamily_iff_isSmoothPath.2 hγ).comp contDiff_fst)
      (fun _ => h₀) (fun p => hγb p.1) (r := r) (contDiff_interpolationStep.comp contDiff_snd)
      (fun p => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      (K := {p : ℝ × ℝ | p.2 ≤ 1 / 8 ∨ 7 / 8 ≤ p.2})
      (U := {p : ℝ × ℝ | p.2 < 1 / 4 ∨ 3 / 4 < p.2})
      ((isClosed_le continuous_snd continuous_const).union
        (isClosed_le continuous_const continuous_snd))
      ((isOpen_lt continuous_snd continuous_const).union
        (isOpen_lt continuous_const continuous_snd))
      (fun p hp => hp.imp (fun h => h.trans_lt (by norm_num)) fun h =>
        lt_of_lt_of_le (by norm_num) h)
      fun p hp => hp.elim (fun h => Or.inl (interpolationStep_eq_zero h.le))
        fun h => Or.inr (Or.inl (interpolationStep_eq_one h.le))
    have hbot : ∀ s t, t ≤ 1 / 8 → IsExtension (Embedding.refl _) b₀ (H (s, t)) := fun s t ht =>
      (hK (s, t) (Or.inl ht)).1 (Or.inl (interpolationStep_eq_zero (ht.trans (by norm_num))))
    have htop : ∀ s t, 7 / 8 ≤ t → IsExtension (Embedding.refl _) (γ s) (H (s, t)) :=
      fun s t ht => (hK (s, t) (Or.inr ht)).2
        (interpolationStep_eq_one (le_trans (by norm_num) ht))
    have hline : ∀ s, IsSmoothPath fun t => H (s, t) := fun s =>
      hH.isSmoothPath_comp (contDiff_const.prodMk contDiff_id)
    have hcol : ∀ t, IsSmoothPath fun s => H (s, t) := fun t =>
      hH.isSmoothPath_comp (contDiff_id.prodMk contDiff_const)
    choose Φ hΦ0 hΦ hΦh using fun s => hP.exists_horizontal (hline s) 0 w
      (vacua_eq_of_isExtension (hbot s 0 (by norm_num)) ▸ hw)
    have hend : IsHorizontal hN (fun s => H (s, 1)) l fun s => Φ s 1 :=
      hP.horizontal_square hH (Φ := fun p => Φ p.1 p.2) (fun p => hΦ p.1 p.2) hΦh (t₀ := 0)
        (by simp only [hΦ0]
            exact isHorizontal_const (hcol 0) (fun s => hbot s 0 (by norm_num)) hw) 1
    have hψ : (fun s => ψ (γ s)) = fun s => Φ s 1 := funext fun s => hval (γ s) _ _
      ⟨hline s, fun t => hHb _, hbot s, htop s, hΦ s, hΦh s, hΦ0 s⟩
    rw [hψ]
    exact hend.congr_isExtension (hcol 1) hγ fun s => (htop s 1 (by norm_num)).symm
  · rw [hval b₀ (fun _ => b₀) (fun _ => w)
      ⟨PointedCurve.isSmoothFamily_iff_isSmoothPath.1 (PointedCurve.isSmoothFamily_const b₀),
        fun _ => h₀, fun _ _ => IsExtension.refl b₀, fun _ _ => IsExtension.refl b₀, fun _ => hw,
        isHorizontal_const (PointedCurve.isSmoothFamily_iff_isSmoothPath.1
          (PointedCurve.isSmoothFamily_const b₀)) (fun _ => IsExtension.refl b₀) hw, rfl⟩]

end IsFlatFamily

/-- The family `ψ` is the **restriction** of `Ψ` along `j`: propagation of vacua matches their
values at the curves based at `G` and at those which they extend. -/
def IsRestriction (j : Fin m ↪ Fin m') (G : Frame S m')
    (ψ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m))
    (Ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')) : Prop :=
  ∀ b e, e.IsBasedAt G → IsExtension j b e → IsPropagation hN j l (ψ b) (Ψ e)

variable {ψ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)}
  {Ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')}

/-- **Restriction is checked at one curve.** -/
theorem IsRestriction.of_apply (hP : HasParallelTransport hN l) (hj : IsSubframe j F G)
    (hψ : IsFlatFamily F ψ) (hΨ : IsFlatFamily G Ψ) {b : PointedCurve S m}
    {e : PointedCurve S m'} (he : e.IsBasedAt G) (hbe : IsExtension j b e)
    (h : IsPropagation hN j l (ψ b) (Ψ e)) : IsRestriction j G ψ Ψ := by
  intro b' e' he' hbe'
  obtain ⟨γ, hγ, hγb, hs, hend⟩ := PointedCurve.exists_based_path G he he'
  have hx : ∀ t x, ∃ i : PointIndex S m,
      (γ t).point (i.map id j) ∈ connectedComponent (α := S.surface.carrier) x := fun t x => by
    obtain ⟨i, hi⟩ := F.exists_point_mem x
    exact ⟨i, by rwa [(hγb t _).1, hj.point_map]⟩
  set β : ℝ → PointedCurve S m := fun t => (γ t).keepPoints j (hx t)
  have hext : ∀ t, IsExtension j (β t) (γ t) := fun t => (γ t).isExtension_keepPoints j (hx t)
  have hβ : IsSmoothPath β := hγ.of_isExtension hx
  have hβb : ∀ t, (β t).IsBasedAt F := fun t => hj.isBasedAt (hγb t) (hext t)
  choose φ hφ hφp using fun t => (hext t).exists_isPropagation_left (hΨ.mem_vacua _ (hγb t))
  have hφh : IsHorizontal hN β l φ := (hΨ.isHorizontal γ hγ hγb).of_isPropagation hβ hγ hext
    (fun t k _ => exists_isProjectiveConnectionSeries (γ t).complexStructure S.isIntegralLagrangian
      ((γ t).insertion.2 (Sum.inr k)).1 ((γ t).insertion.2 (Sum.inr k)).2.1
      ((γ t).insertion.2 (Sum.inr k)).2.2) hφp
  have key : ∀ {a : PointedCurve S m} {d : PointedCurve S m'} (t : ℝ), d.IsBasedAt G →
      IsExtension j a d → IsExtension (Embedding.refl _) d (γ t) →
        ψ a = ψ (β t) ∧ Ψ d = Ψ (γ t) := fun {a d} t hd had hdt =>
    ⟨hψ.eq_of_isExtension a _ (hj.isBasedAt hd had)
      (IsExtension.of_trans (j := Embedding.refl _) (j' := j) (had.trans hdt) (hext t)),
      hΨ.eq_of_isExtension d _ hd hdt⟩
  obtain ⟨hb0, he0⟩ := key 0 he hbe (hs 0 (by norm_num))
  obtain ⟨hb1, he1⟩ := key 1 he' hbe' (hend 1 (by norm_num))
  rw [hb0, he0] at h
  have heq : ψ (β 1) = φ 1 := hP.eq_of_horizontal hβ (fun t => hψ.mem_vacua _ (hβb t))
    (hψ.isHorizontal β hβ hβb) hφ hφh (t₀ := 0) (h.eq_left (hφp 0)) 1
  rw [hb1, he1, heq]
  exact hφp 1

/-- Restrictions compose. -/
theorem IsRestriction.trans {H : Frame S m''} {j' : Fin m' ↪ Fin m''}
    {Θ : PointedCurve S m'' → Module.Dual ℂ (StateSpace hN l m'')} (hj' : IsSubframe j' G H)
    (h : IsRestriction j G ψ Ψ) (h' : IsRestriction j' H Ψ Θ) :
    IsRestriction (j.trans j') H ψ Θ := fun b e he hbe => by
  obtain ⟨d, hd, hde⟩ := hj'.exists_keep he
  exact (h b d hd (hbe.of_trans hde)).trans (h' d e he hde)

/-- A restriction of a restriction determines the first. -/
theorem IsRestriction.of_trans {H : Frame S m''} {j' : Fin m' ↪ Fin m''}
    {Θ : PointedCurve S m'' → Module.Dual ℂ (StateSpace hN l m'')} (hj' : IsSubframe j' G H)
    (hΨ : IsFlatFamily G Ψ) (h : IsRestriction (j.trans j') H ψ Θ)
    (h' : IsRestriction j' H Ψ Θ) : IsRestriction j G ψ Ψ := fun b d hd hbd => by
  obtain ⟨e, he, hde⟩ := hj'.exists_extend hd
  obtain ⟨φ, -, hφ⟩ := hbd.exists_isPropagation_left (hΨ.mem_vacua d hd)
  rw [(h b e he (hbd.trans hde)).eq_left (hφ.trans (h' d e he hde))]
  exact hφ

/-- **A flat family restricts to a subframe.** -/
theorem IsFlatFamily.exists_restriction (hP : HasParallelTransport hN l) (hj : IsSubframe j F G)
    (hΨ : IsFlatFamily G Ψ) :
    ∃ ψ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m),
      IsFlatFamily F ψ ∧ IsRestriction j G ψ Ψ := by
  obtain ⟨C⟩ := exists_complexStructure S.surface
  obtain ⟨e, -, he⟩ := PointedCurve.exists_based G C
  obtain ⟨b, hb, hbe⟩ := hj.exists_keep he
  obtain ⟨w, hw, hwp⟩ := hbe.exists_isPropagation_left (hΨ.mem_vacua e he)
  obtain ⟨ψ, hψ, hψb⟩ := IsFlatFamily.exists_through hP hb hw
  exact ⟨ψ, hψ, .of_apply hP hj hψ hΨ he hbe (hψb.symm ▸ hwp)⟩

/-- **A flat family lifts to a larger frame.** -/
theorem IsFlatFamily.exists_lift (hP : HasParallelTransport hN l) (hj : IsSubframe j F G)
    (hψ : IsFlatFamily F ψ) :
    ∃ Ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m'),
      IsFlatFamily G Ψ ∧ IsRestriction j G ψ Ψ := by
  obtain ⟨C⟩ := exists_complexStructure S.surface
  obtain ⟨b, -, hb⟩ := PointedCurve.exists_based F C
  obtain ⟨e, he, hbe⟩ := hj.exists_extend hb
  obtain ⟨w, hw, hwp⟩ := hbe.exists_isPropagation_right (hψ.mem_vacua b hb)
  obtain ⟨Ψ, hΨ, hΨe⟩ := IsFlatFamily.exists_through hP he hw
  exact ⟨Ψ, hΨ, .of_apply hP hj hψ hΨ he hbe (hΨe.symm ▸ hwp)⟩

/-- Two restrictions agree on the based curves. -/
theorem IsRestriction.eq_left {ψ' : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)}
    (hj : IsSubframe j F G) (h : IsRestriction j G ψ Ψ) (h' : IsRestriction j G ψ' Ψ)
    {b : PointedCurve S m} (hb : b.IsBasedAt F) : ψ b = ψ' b := by
  obtain ⟨e, he, hbe⟩ := hj.exists_extend hb
  exact (h b e he hbe).eq_left (h' b e he hbe)

/-- Two lifts agree on the based curves. -/
theorem IsRestriction.eq_right {Ψ' : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')}
    (hj : IsSubframe j F G) (hΨ : IsFlatFamily G Ψ) (hΨ' : IsFlatFamily G Ψ')
    (h : IsRestriction j G ψ Ψ) (h' : IsRestriction j G ψ Ψ')
    {e : PointedCurve S m'} (he : e.IsBasedAt G) : Ψ e = Ψ' e := by
  obtain ⟨b, -, hbe⟩ := hj.exists_keep he
  exact IsPropagation.eq_right hbe (hΨ.mem_vacua e he) (hΨ'.mem_vacua e he) (h b e he hbe)
    (h' b e he hbe)

/-- Restriction only depends on the values of the lift at the based curves. -/
theorem IsRestriction.congr_right {Ψ' : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')}
    (h : IsRestriction j G ψ Ψ) (he : ∀ e, e.IsBasedAt G → Ψ e = Ψ' e) :
    IsRestriction j G ψ Ψ' := fun b e hb hbe => he e hb ▸ h b e hb hbe

/-- Flat families equal at one based curve are equal at all. -/
theorem IsFlatFamily.eq_of_apply (hP : HasParallelTransport hN l)
    {ψ' : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)} (hψ : IsFlatFamily F ψ)
    (hψ' : IsFlatFamily F ψ') (h₀ : b₀.IsBasedAt F) (h : ψ b₀ = ψ' b₀) (hb : b.IsBasedAt F) :
    ψ b = ψ' b := by
  obtain ⟨γ, hγ, hγb, hs, he⟩ := PointedCurve.exists_based_path F h₀ hb
  have h0 := hs 0 (by norm_num)
  have h1 := he 1 (by norm_num)
  rw [hψ.eq_of_isExtension b _ hb h1, hψ'.eq_of_isExtension b _ hb h1]
  refine hP.eq_of_horizontal hγ (fun t => hψ.mem_vacua _ (hγb t)) (hψ.isHorizontal γ hγ hγb)
    (fun t => hψ'.mem_vacua _ (hγb t)) (hψ'.isHorizontal γ hγ hγb) (t₀ := 0) ?_ 1
  rw [← hψ.eq_of_isExtension b₀ _ h₀ h0, ← hψ'.eq_of_isExtension b₀ _ h₀ h0]
  exact h

end FarTopology.ConformalBlocks

end
