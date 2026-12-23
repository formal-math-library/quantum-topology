/-
Isotopies of Kirby tangles with free ends.
-/
import Canon.Lemmas.StatementNotions.KirbyOperations
import Canon.Lemmas.Tangle.JoinedFamily

/-!
# Isotopies of Kirby tangles

The ends of a Kirby tangle may slide along their lines during an isotopy, and the box may be
rescaled.  The disks of the dotted unknots move with the tangle.

## Main definitions

* `StatementNotions.KirbyTangle.IsReparam`: other parametrisations of a Kirby tangle.
* `StatementNotions.KirbyTangle.IsSmoothFamily`: smooth families of Kirby tangles.
* `StatementNotions.KirbyTangle.FreeEndIsotopic`: isotopy with free ends, an equivalence relation.

## Main results

* `StatementNotions.KirbyTangle.FreeEndIsotopic.exists_isSmoothFamily`: in one box, one family is
  enough.
-/

open Function Metric Set TangleB StatementNotions.KirbyDrawing
open scoped ContDiff

noncomputable section

namespace StatementNotions.KirbyTangle

variable {a c m : ℕ} {K K' K'' : KirbyTangle a c m}

/-- The Kirby tangles `K` and `K'` are the same, up to the numbering and the parametrisation of
their components. -/
def IsReparam (K K' : KirbyTangle a c m) : Prop :=
  K.toFramedTangleB.IsReparam K'.toFramedTangleB ∧ range K.disk = range K'.disk

/-- A smooth family of Kirby tangles in one box, with their disks. -/
def IsSmoothFamily (T : ℝ → KirbyTangle a c m) : Prop :=
  FramedTangleB.IsSmoothFamily (fun s => (T s).toFramedTangleB) ∧
    ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => (T p.1).disk i p.2

/-- **Isotopy with free ends**: after a rescaling of its box, a smooth family of Kirby tangles leads
from `K` to `K'`. -/
def FreeEndIsotopic (K K' : KirbyTangle a c m) : Prop :=
  ∃ (K₁ : KirbyTangle a c m) (T : ℝ → KirbyTangle a c m), K.IsRescaling K₁ ∧ IsSmoothFamily T ∧
    K₁.IsReparam (T 0) ∧ (T 1).IsReparam K'

/-! ### Parametrisations -/

theorem isReparam_iff : K.IsReparam K' ↔
    K.toTangleB.IsReparam K'.toTangleB ∧ range K.disk = range K'.disk :=
  and_congr_left fun _ =>
    ⟨fun h => h.toTangleB, FramedTangleB.isReparam_of_isBlackboard K.isBlackboard K'.isBlackboard⟩

theorem IsReparam.refl (K : KirbyTangle a c m) : K.IsReparam K :=
  ⟨.refl _, rfl⟩

theorem IsReparam.symm (h : K.IsReparam K') : K'.IsReparam K :=
  ⟨h.1.symm, h.2.symm⟩

theorem IsReparam.trans (h : K.IsReparam K') (h' : K'.IsReparam K'') : K.IsReparam K'' :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- The disks of two parametrisations have the same numbers after a permutation. -/
theorem exists_perm_disk (h : range K.disk = range K'.disk) :
    ∃ π : Equiv.Perm (Fin m), ∀ i, K'.disk (π i) = K.disk i := by
  have hi : Injective K.disk := fun i j e =>
    (K.areSpanningDisks.2.1 i j 0 (by simp) 0 (by simp) (congrFun e 0)).1
  choose π hπ using fun i => h.subset (mem_range_self i)
  exact ⟨.ofBijective π (Finite.injective_iff_bijective.1 fun i j e =>
    hi ((hπ i).symm.trans ((congrArg K'.disk e).trans (hπ j)))), hπ⟩

/-- The Kirby tangle with the tangle `T` and with the disks `Δ`, which are those of another one up
to the numbering and the parametrisation. -/
def ofTangle (T : TangleB a c) (Δ : Fin m → ℂ → ℝ × ℝ × ℝ)
    (h : ∃ (K : KirbyTangle a c m) (π : Equiv.Perm (Fin m)), K.toTangleB.IsReparam T ∧
      ∀ i, Δ i = K.disk (π i)) : KirbyTangle a c m :=
  have hT : ∀ q ∈ T.orientedCarrier, q.2.1 ≠ 0 ∨ q.2.2.2 ≠ 0 := fun q hq => by
    obtain ⟨K, π, h, -⟩ := h
    rw [h.orientedCarrier_eq] at hq
    exact K.isBlackboard.fst_ne_zero_or_of_mem_orientedCarrier hq
  .ofDisks (FramedTangleB.blackboard T
      (fun i t ht => hT (T.arc i t, deriv (T.arc i) t) (Or.inl ⟨i, t, ht, 1, one_pos, by simp⟩))
      fun j t => hT (T.circle j t, deriv (T.circle j) t) (Or.inr ⟨j, t, 1, one_pos, by simp⟩))
    Δ ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩ (by
      obtain ⟨K, π, h, hΔ⟩ := h
      have hK := K.areSpanningDisks.of_orientedCarrier_eq h.width_eq h.height_eq
        h.orientedCarrier_eq.symm
      obtain rfl : Δ = K.disk ∘ π := funext hΔ
      exact ⟨fun i => hK.1 _, fun i j w hw w' hw' e =>
        (hK.2.1 _ _ w hw w' hw' e).imp_left fun h => π.injective h, fun i => hK.2.2.1 _,
        fun i => hK.2.2.2 _⟩)

theorem isReparam_ofTangle (K : KirbyTangle a c m) {T : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    {h} (hT : K.toTangleB.IsReparam T) (hΔ : range K.disk = range Δ) :
    K.IsReparam (ofTangle T Δ h) :=
  isReparam_iff.2 ⟨hT, hΔ⟩

theorem isSmoothFamily_ofTangle {T : ℝ → TangleB a c} {Δ : ℝ → Fin m → ℂ → ℝ × ℝ × ℝ}
    (h : ∀ s, ∃ (K : KirbyTangle a c m) (π : Equiv.Perm (Fin m)), K.toTangleB.IsReparam (T s) ∧
      ∀ i, Δ s i = K.disk (π i)) (hT : TangleB.IsSmoothFamily T)
    (hΔ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℂ => Δ p.1 i p.2) :
    IsSmoothFamily fun s => ofTangle (T s) (Δ s) (h s) :=
  ⟨⟨hT, fun _ => contDiff_const, fun _ => contDiff_const⟩, hΔ⟩

/-! ### Rescalings -/

section Rescale

variable {f g : ℝ → ℝ} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)

theorem IsReparam.rescale (h : K.IsReparam K') :
    (K.rescale hf hg hf0 hg0).IsReparam (K'.rescale hf hg hf0 hg0) := by
  refine ⟨h.1.rescale hf hg hf0 hg0, ?_⟩
  have e : ∀ L : KirbyTangle a c m, range (L.rescale hf hg hf0 hg0).disk =
      (fun (Δ : ℂ → ℝ × ℝ × ℝ) w => (f (Δ w).1, (Δ w).2.1, g (Δ w).2.2)) '' range L.disk :=
    fun L => range_comp (fun (Δ : ℂ → ℝ × ℝ × ℝ) w => (f (Δ w).1, (Δ w).2.1, g (Δ w).2.2)) L.disk
  rw [e, e, h.2]

theorem IsSmoothFamily.rescale {T : ℝ → KirbyTangle a c m} (hT : IsSmoothFamily T) :
    IsSmoothFamily fun s => (T s).rescale hf hg hf0 hg0 :=
  ⟨hT.1.rescale hf hg hf0 hg0, fun i => contDiff_scale hf hg (hT.2 i)⟩

theorem isReparam_rescale_invFun (K : KirbyTangle a c m) (hf0' : invFun f 0 = 0)
    (hg0' : invFun g 0 = 0) :
    ((K.rescale hf hg hf0 hg0).rescale hf.invFun hg.invFun hf0' hg0').IsReparam K :=
  isReparam_iff.2 ⟨(K.toTangleB.rescale_rescale_invFun hf hg hf0 hg0 hf0' hg0').symm ▸ .refl _,
    congrArg range (funext₂ fun _ _ =>
      Prod.ext (hf.invFun_apply _) (Prod.ext rfl (hg.invFun_apply _)))⟩

theorem IsRescaling.trans_rescale (h : K.IsRescaling K') :
    K.IsRescaling (K'.rescale hf hg hf0 hg0) := by
  obtain ⟨f', g', h, hd⟩ := h
  refine ⟨fun x => f (f' x), fun x => g (g' x), .of_forall (hf.comp h.diffeo_fst)
    (hg.comp h.diffeo_snd) ((congrArg f h.fst_zero).trans hf0) (congrArg f h.fst_width)
    ((congrArg g h.snd_zero).trans hg0) (congrArg g h.snd_height) (fun i t => ?_) fun j t => ?_,
    fun i w => ?_⟩
  · exact congrArg (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, g p.2.2)) (h.arc_eq i t)
  · exact congrArg (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, g p.2.2)) (h.circle_eq j t)
  · exact congrArg (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, g p.2.2)) (hd i w)

end Rescale

theorem IsRescaling.exists_isReparam (h : K.IsRescaling K') :
    ∃ (f g : ℝ → ℝ) (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0),
      (K.rescale hf hg hf0 hg0).IsReparam K' := by
  obtain ⟨f, g, h, hd⟩ := h
  exact ⟨f, g, h.diffeo_fst, h.diffeo_snd, h.fst_zero, h.snd_zero,
    isReparam_iff.2 ⟨isReparam_of_eqOn h.fst_width h.snd_height (fun i t _ => h.arc_eq i t)
      h.circle_eq, congrArg range (funext₂ fun i w => (hd i w).symm)⟩⟩

/-! ### Families -/

theorem IsSmoothFamily.comp {T : ℝ → KirbyTangle a c m} (hT : IsSmoothFamily T) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) : IsSmoothFamily fun s => T (ρ s) :=
  ⟨hT.1.comp hρ, fun i => (hT.2 i).comp ((hρ.comp contDiff_fst).prodMk contDiff_snd)⟩

/-- A smooth family can be joined to one that starts where it ends. -/
theorem IsSmoothFamily.exists_join {F G : ℝ → KirbyTangle a c m} (hF : IsSmoothFamily F)
    (hG : IsSmoothFamily G) (h : (F 1).IsReparam (G 0)) :
    ∃ H : ℝ → KirbyTangle a c m, IsSmoothFamily H ∧ (F 0).IsReparam (H 0) ∧
      (G 1).IsReparam (H 1) := by
  obtain ⟨T, hT, hT0, hTG⟩ := hG.1.1.exists_reparam h.1.toTangleB
  obtain ⟨π, hπ⟩ := exists_perm_disk h.2
  have hF' : TangleB.IsSmoothFamily fun s => (F s).toTangleB := hF.1.1
  have h' : ∀ s, ∃ (K : KirbyTangle a c m) (ρ : Equiv.Perm (Fin m)),
      K.toTangleB.IsReparam (join (fun s => (F s).toTangleB) T s) ∧
        ∀ i, join (fun s => (F s).disk) (fun s i => (G s).disk (π i)) s i = K.disk (ρ i) :=
    fun s => by
      unfold join
      split_ifs
      exacts [⟨F _, 1, .refl _, fun _ => rfl⟩, ⟨G _, π, hTG _, fun _ => rfl⟩]
  refine ⟨_, isSmoothFamily_ofTangle (T := join (fun s => (F s).toTangleB) T)
      (Δ := join (fun s => (F s).disk) fun s i => (G s).disk (π i)) h' (hF'.join hT hT0.symm)
      fun i => ?_,
    isReparam_ofTangle _ ?_ ?_, isReparam_ofTangle _ ?_ ?_⟩
  · have e : ∀ s w, join (fun s => (F s).disk) (fun s i => (G s).disk (π i)) s i w =
        join (fun s => (F s).disk i) (fun s => (G s).disk (π i)) s w := fun s w =>
      congrFun (apply_join (fun Δ : Fin m → ℂ → ℝ × ℝ × ℝ => Δ i) s) w
    simp only [e]
    exact contDiff_join (hF.2 i) (hG.2 (π i)) (hπ i).symm
  · rw [join_zero]
    exact .refl _
  · rw [join_zero]
  · rw [join_one]
    exact hTG 1
  · rw [join_one]
    exact (π.surjective.range_comp (G 1).disk).symm

/-! ### Isotopy with free ends -/

namespace FreeEndIsotopic

theorem refl (K : KirbyTangle a c m) : K.FreeEndIsotopic K :=
  ⟨K, fun _ => K, isRescaling_refl K, ⟨FramedTangleB.isSmoothFamily_const _,
    fun i => (K.areSpanningDisks.1 i).comp contDiff_snd⟩, .refl K, .refl K⟩

theorem symm (h : K.FreeEndIsotopic K') : K'.FreeEndIsotopic K := by
  obtain ⟨K₁, T, hK, hT, h0, h1⟩ := h
  obtain ⟨f, g, hf, hg, hf0, hg0, hr⟩ := hK.exists_isReparam
  have hf0' := hf.invFun_zero hf0
  have hg0' := hg.invFun_zero hg0
  refine ⟨_, fun s => (T (1 - s)).rescale hf.invFun hg.invFun hf0' hg0',
    K'.isRescaling_rescale hf.invFun hg.invFun hf0' hg0',
    (hT.comp (contDiff_const.sub contDiff_id)).rescale hf.invFun hg.invFun hf0' hg0', ?_, ?_⟩
  · simpa using h1.symm.rescale hf.invFun hg.invFun hf0' hg0'
  · simpa using ((hr.trans h0).symm.rescale hf.invFun hg.invFun hf0' hg0').trans
      (isReparam_rescale_invFun hf hg hf0 hg0 K hf0' hg0')

theorem trans (h : K.FreeEndIsotopic K') (h' : K'.FreeEndIsotopic K'') :
    K.FreeEndIsotopic K'' := by
  obtain ⟨K₁, T, hK, hT, h0, h1⟩ := h
  obtain ⟨K₂, T', hK', hT', h0', h1'⟩ := h'
  obtain ⟨f, g, hf, hg, hf0, hg0, hr⟩ := hK'.exists_isReparam
  obtain ⟨H, hH, hH0, hH1⟩ := (hT.rescale hf hg hf0 hg0).exists_join hT'
    ((h1.rescale hf hg hf0 hg0).trans (hr.trans h0'))
  exact ⟨_, H, hK.trans_rescale hf hg hf0 hg0, hH, (h0.rescale hf hg hf0 hg0).trans hH0,
    hH1.symm.trans h1'⟩

end FreeEndIsotopic

theorem FreeEndIsotopic.of_isPlanarIsotopic (h : K.IsPlanarIsotopic K') : K.FreeEndIsotopic K' := by
  obtain ⟨K₁, T, h₁, hT, hd, -, h0, h0', h1, h1'⟩ := h
  exact ⟨K₁, T, h₁, ⟨hT, hd⟩, ⟨h0, h0'⟩, h1, h1'⟩

/-- Between Kirby tangles in one box no rescaling is needed. -/
theorem FreeEndIsotopic.exists_isSmoothFamily (h : K.FreeEndIsotopic K') (hw : K.width = K'.width)
    (hh : K.height = K'.height) :
    ∃ T : ℝ → KirbyTangle a c m, IsSmoothFamily T ∧ K.IsReparam (T 0) ∧ (T 1).IsReparam K' := by
  obtain ⟨K₁, T, ⟨f, g, hr, hd⟩, hT, h0, h1⟩ := h
  have hfw : f K.width = K.width := by
    rw [hr.fst_width, h0.1.toTangleB.width_eq, hw, ← h1.1.toTangleB.width_eq]
    exact hT.1.1.width_eq 0 1
  have hgh : g K.height = K.height := by
    rw [hr.snd_height, h0.1.toTangleB.height_eq, hh, ← h1.1.toTangleB.height_eq]
    exact hT.1.1.height_eq 0 1
  -- the box is rescaled in the course of time
  obtain ⟨l, hl⟩ : ∃ l : (ℝ → ℝ) → ℝ → ℝ → ℝ,
      l = fun f s x => x + s.smoothTransition * (f x - x) := ⟨_, rfl⟩
  have hl' : ∀ {f : ℝ → ℝ}, IsIncrDiffeo f → ∀ s, IsIncrDiffeo (l f s) := fun hf s => by
    rw [hl]
    exact hf.lerp_id (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hx : ∀ {f : ℝ → ℝ} {x : ℝ}, f x = x → ∀ s, l f s x = x := fun h s => by
    simp [hl, h]
  have hs : ∀ {f : ℝ → ℝ}, IsIncrDiffeo f → ContDiff ℝ ∞ fun q : ℝ × ℝ => l f q.1 q.2 :=
    fun hf => by
      rw [hl]
      exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hf.contDiff.comp contDiff_snd).sub contDiff_snd))
  have hγ : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : E → ℝ × ℝ × ℝ},
      ContDiff ℝ ∞ γ → ContDiff ℝ ∞ fun p : ℝ × E =>
        (l f p.1 (γ p.2).1, (γ p.2).2.1, l g p.1 (γ p.2).2.2) := fun {E} _ _ γ h => by
    have h := h.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := E))
    exact ((hs hr.diffeo_fst).comp (contDiff_fst.prodMk h.fst)).prodMk (h.snd.fst.prodMk
      ((hs hr.diffeo_snd).comp (contDiff_fst.prodMk h.snd.snd)))
  let F := fun s => K.rescale (hl' hr.diffeo_fst s) (hl' hr.diffeo_snd s) (hx hr.fst_zero s)
    (hx hr.snd_zero s)
  have h' : ∀ s, ∃ (L : KirbyTangle a c m) (π : Equiv.Perm (Fin m)),
      L.toTangleB.IsReparam (F s).toTangleB ∧ ∀ i, (F s).disk i = L.disk (π i) :=
    fun s => ⟨F s, 1, .refl _, fun _ => rfl⟩
  have e0 : ∀ p : ℝ × ℝ × ℝ, (l f 0 p.1, p.2.1, l g 0 p.2.2) = p := fun p => by simp [hl]
  have e1 : ∀ p : ℝ × ℝ × ℝ, (l f 1 p.1, p.2.1, l g 1 p.2.2) = (f p.1, p.2.1, g p.2.2) :=
    fun p => by simp [hl]
  obtain ⟨H, hH, hH0, hH1⟩ := (isSmoothFamily_ofTangle h' (.of_forall
      (fun s => (hx hfw s).trans (hx hfw 0).symm) (fun s => (hx hgh s).trans (hx hgh 0).symm)
      (fun i => hγ (K.arc_contDiff i)) fun j => hγ (K.circle_contDiff j))
      fun i => hγ (K.areSpanningDisks.1 i)).exists_join hT
    (.trans (.symm (isReparam_ofTangle K₁ (isReparam_of_eqOn
      (hr.fst_width.symm.trans (hfw.trans (hx hfw 1).symm))
      (hr.snd_height.symm.trans (hgh.trans (hx hgh 1).symm))
      (fun i t _ => (e1 _).trans (hr.arc_eq i t).symm)
      fun j t => (e1 _).trans (hr.circle_eq j t).symm)
      (congrArg range (funext₂ fun i w => (hd i w).trans (e1 _).symm)))) h0)
  exact ⟨H, hH, (isReparam_ofTangle K (isReparam_of_eqOn (hx hfw 0).symm (hx hgh 0).symm
    (fun i t _ => e0 _) fun j t => e0 _)
    (congrArg range (funext₂ fun i w => (e0 _).symm))).trans hH0, hH1.symm.trans h1⟩

end StatementNotions.KirbyTangle

end
