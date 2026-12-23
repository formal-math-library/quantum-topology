/-
Gluing into a collar is an action of the framed HOMFLYPT skein algebra of the surface.
-/
import Canon.Homfly.FramedCollarAction

/-!
# The action of the framed HOMFLYPT skein algebra of a surface along a collar

Along an end collar `e : F × ℝ → M` the bilinear gluing map makes the framed HOMFLYPT skein of `M`
a left module over the skein algebra of `F`.  For three links the two bracketings are joined by
one isotopy, which moves the heights of the collar along straight lines: the first link stays
above the second, and the second above the shrunk copy of the link of `M`.

## Main results

* `SkeinStructure.isBandFamily_levels`: two links at separated levels of a collar beside a pushed
  link of the manifold.
* `SkeinStructure.collarAction_mk`, `SkeinStructure.collarAction_one`: the value on the classes of
  two links, and the action of the empty link.
* `SkeinStructure.collarAction_mul`: a product acts by the composite.
* `SkeinStructure.exists_algHom_collarAction`: gluing is a homomorphism of algebras.
-/

namespace SkeinStructure

open scoped Manifold ContDiff
open Skein Set Function Homfly FramedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M} {e : F × ℝ → M}

/-- Two mixtures of height changes compare as their ends do. -/
theorem mix_lt_mix {f₀ f₁ g₀ g₁ : ℝ → ℝ} {s t : ℝ} (h₀ : f₀ s < g₀ t) (h₁ : f₁ s < g₁ t) (u : ℝ) :
    Height.mix f₀ f₁ u s < Height.mix g₀ g₁ u t := by
  have h := Height.mix_weights_pos (sub_pos.2 h₀) (sub_pos.2 h₁) u
  simp only [Height.mix]
  linarith

omit [T2Space M] in
/-- Links of the surface at levels `f` and `g` of a collar, `f` above `g`, beside a link of the
manifold pushed below both, together form a family of bands. -/
theorem isBandFamily_levels (h : IsCollarOfEnd oF o e) {f g φ : ℝ → ℝ} (cf : ContDiff ℝ ∞ f)
    (df : ∀ t, 0 < deriv f t) (cg : ContDiff ℝ ∞ g) (dg : ∀ t, 0 < deriv g t)
    (cφ : ContDiff ℝ ∞ φ) (dφ : ∀ t, 0 < deriv φ t) (hφ : ∀ t, t ≤ 0 → φ t = t)
    (hfg : ∀ s t, g t < f s) (hgφ : ∀ s t, φ t < g s) {n₁ n₂ n₃ : ℕ}
    {b₁ : Fin n₁ → ℝ × ℝ → F × ℝ} {b₂ : Fin n₂ → ℝ × ℝ → F × ℝ} {b₃ : Fin n₃ → ℝ × ℝ → M}
    (hb₁ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b₁) (hb₂ : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b₂)
    (hb₃ : IsBandFamily I' b₃) :
    IsBandFamily I' (Fin.append (Fin.append (fun i p => e ((b₁ i p).1, f (b₁ i p).2))
      fun i p => e ((b₂ i p).1, g (b₂ i p).2)) fun i p => Collar.push e φ (b₃ i p)) := by
  have hlevel : ∀ (k : ℝ → ℝ), ContDiff ℝ ∞ k → (∀ t, 0 < deriv k t) → ∀ {n : ℕ}
      {b : Fin n → ℝ × ℝ → F × ℝ}, IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b →
      IsBandFamily I' fun i p => e ((b i p).1, k (b i p).2) := fun k ck dk n b hb =>
    hb.comp_of_preserves (Collar.contMDiff_level h.1.contMDiff ck)
      (Collar.injective_level h.2.1 dk) (Collar.preserves_level h.1.contMDiff h.2.2.1 ck dk)
  have hne : ∀ (k : ℝ → ℝ), (∀ s t, φ t < k s) → ∀ (x : F × ℝ) (w : M),
      e (x.1, k x.2) ≠ Collar.push e φ w := fun k hk x w he => by
    by_cases hw : w ∈ range e
    · obtain ⟨⟨y, r⟩, rfl⟩ := hw
      rw [Collar.push_apply h.2.1] at he
      exact (hk x.2 r).ne' (congrArg Prod.snd (h.2.1 he))
    · rw [Collar.push_of_notMem_range hw] at he
      exact hw ⟨_, he⟩
  refine ((hlevel f cf df hb₁).append (hlevel g cg dg hb₂) (Set.disjoint_left.2 ?_)).append
    (hb₃.comp_of_preserves (Collar.contMDiff_push h.1 h.2.1 h.2.2.2 cφ hφ)
      (Collar.injective_push h.2.1 (Height.injective_of_deriv_pos dφ))
      (Collar.preserves_push h.1 h.2.1 h.2.2.1 h.2.2.2 cφ dφ hφ)) (Set.disjoint_left.2 ?_)
  · rintro x ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, he⟩
    exact (hfg _ _).ne (congrArg Prod.snd (h.2.1 he))
  · rintro x ⟨i, s, t, -, rfl⟩ ⟨j, s', t', -, he⟩
    induction i using Fin.addCases with
    | left i => exact hne f (fun a b => (hgφ a b).trans (hfg a a)) _ _ (by simpa using he.symm)
    | right i => exact hne g hgφ _ _ (by simpa using he.symm)

variable {R : Type*} [CommRing R] (a z δ : R)

omit [T2Space M] in
/-- Pushing along a collar by a height change which fixes the heights up to `0` does not change
the class of a link. -/
theorem mk_push_eq (h : IsCollarOfEnd oF o e) {φ : ℝ → ℝ} (cφ : ContDiff ℝ ∞ φ)
    (dφ : ∀ t, 0 < deriv φ t) (hφ : ∀ t, t ≤ 0 → φ t = t) {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I' b) (hb' : IsBandFamily I' fun i p => Collar.push e φ (b i p)) :
    mk o a z δ (fun i p => Collar.push e φ (b i p)) hb' = mk o a z δ b hb := by
  have hmix : ∀ u t, t ≤ 0 → Height.mix φ id u t = t := fun u t ht => by
    rw [Height.mix, hφ t ht, id]
    ring
  refine FramedSkein.mk_congr o a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u i p => Collar.push e (Height.mix φ id u) (b i p), Equiv.refl _, fun _ => 1, fun i => ?_,
      fun u _ => hb.comp_of_preserves (Collar.contMDiff_push h.1 h.2.1 h.2.2.2
        (Height.contDiff_mix_apply cφ contDiff_id u) (hmix u)) (Collar.injective_push h.2.1
          (Height.injective_of_deriv_pos (Height.deriv_mix_pos (cφ.differentiable (by simp))
            differentiable_id dφ Height.deriv_id_pos u)))
        (Collar.preserves_push h.1 h.2.1 h.2.2.1 h.2.2.2
          (Height.contDiff_mix_apply cφ contDiff_id u) (Height.deriv_mix_pos
            (cφ.differentiable (by simp)) differentiable_id dφ Height.deriv_id_pos u) (hmix u)),
      fun _ => abs_one, ?_, fun i s t => ?_⟩))
  · exact (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2
      (Φ := fun q => Height.mix φ id q.1 q.2) (Height.contDiff_mix cφ contDiff_id) hmix).comp
        ((contDiff_fst.contMDiff).prodMk ((hb.1 i).comp contDiff_snd.contMDiff))
  · have e0 : Height.mix φ id 0 = φ := funext fun t => Height.mix_zero _ _ t
    funext i p
    simp [e0]
  · have e1 : Height.mix φ id 1 = id := funext fun t => Height.mix_one _ _ t
    simp [e1, Collar.push_id h.2.1]

/-- The value of gluing on the classes of two links. -/
theorem collarAction_mk (h : IsCollarOfEnd oF o e) {n m : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) {c : Fin m → ℝ × ℝ → M} (hc : IsBandFamily I' c) :
    ∃ hbc, collarAction a z δ h (mk (thickenedOrientation oF) a z δ b hb) (mk o a z δ c hc) =
      mk o a z δ
        (Fin.append (fun i p => Collar.outer e (b i p)) fun i p => Collar.shrink e (c i p)) hbc :=
  ⟨_, pushUnion_mk (j := Collar.outer e) (j' := Collar.shrink e) a z δ _ _ _ _ _ _ _ b hb c hc⟩

variable [T2Space F]

/-- The empty link of the surface acts by the identity. -/
theorem collarAction_one (h : IsCollarOfEnd oF o e) :
    collarAction a z δ h 1 = LinearMap.id := by
  refine hom_ext fun n b hb => ?_
  have hb' : IsBandFamily I' fun i p => Collar.shrink e (b i p) :=
    hb.comp_of_preserves (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2)
      (Collar.injective_shrink h.2.1) (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
  obtain ⟨_, he⟩ := collarAction_mk a z δ h (IsBandFamily.of_fin_zero
    (I := I.prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ)) hb
  refine he.trans (Eq.trans (b := mk o a z δ (fun i p => Collar.shrink e (b i p)) hb')
    (FramedSkein.mk_congr o a z δ ?_) (mk_push_eq a z δ h
      Collar.contDiff_squeeze Collar.deriv_squeeze_pos
      (fun _ => Collar.squeeze_of_nonpos) hb hb'))
  refine OrientedLinkClass.mk_eq_of_reindex _ hb' (finCongr (Nat.zero_add n)) fun i => ?_
  induction i using Fin.addCases with
  | left i => exact i.elim0
  | right i =>
    rw [Fin.append_right]
    exact congrArg (fun k p => Collar.shrink e (b k p)) (Fin.ext (by simp))

/-- A product of the skein algebra of the surface acts along a collar by the composite. -/
theorem collarAction_mul (h : IsCollarOfEnd oF o e) (x y : FramedSkeinAlgebra oF a z δ) :
    collarAction a z δ h (x * y) = collarAction a z δ h x * collarAction a z δ h y := by
  set A := collarAction a z δ h with hA
  suffices key : (LinearMap.llcomp R _ _ _ A).comp (FramedSkeinAlgebra.mul oF a z δ) =
      LinearMap.mk₂ R (fun x y => A x * A y) (fun _ _ _ => by rw [map_add, add_mul])
        (fun _ _ _ => by rw [map_smul, smul_mul_assoc]) (fun _ _ _ => by rw [map_add, mul_add])
        (fun _ _ _ => by rw [map_smul, mul_smul_comm]) from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine hom_ext fun n₁ b₁ hb₁ => hom_ext fun n₂ b₂ hb₂ => hom_ext fun n₃ b₃ hb₃ => ?_
  simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.mk₂_apply,
    Module.End.mul_apply, FramedSkeinAlgebra.mul_mk, hA]
  rw [(collarAction_mk a z δ h (hb₁.stack hb₂) hb₃).choose_spec,
    (collarAction_mk a z δ h hb₂ hb₃).choose_spec,
    (collarAction_mk a z δ h hb₁ _).choose_spec]
  -- the height changes at the two ends
  have cl := Collar.contDiff_lift
  have cs := Collar.contDiff_squeeze
  have hdl : Differentiable ℝ Collar.lift := cl.differentiable (by simp)
  have hds : Differentiable ℝ Collar.squeeze := cs.differentiable (by simp)
  have cU := cl.comp Height.contDiff_up
  have cD := cl.comp Height.contDiff_down
  have cM := cs.comp cl
  have cS := cs.comp cs
  have dU := Collar.deriv_comp_pos hdl Height.differentiable_up Collar.deriv_lift_pos
    Height.deriv_up_pos
  have dD := Collar.deriv_comp_pos hdl Height.differentiable_down Collar.deriv_lift_pos
    Height.deriv_down_pos
  have dM := Collar.deriv_comp_pos hds hdl Collar.deriv_squeeze_pos Collar.deriv_lift_pos
  have dS := Collar.deriv_comp_pos hds hds Collar.deriv_squeeze_pos Collar.deriv_squeeze_pos
  -- the levels at the time `u`
  let top : ℝ → ℝ → ℝ := Height.mix (Collar.lift ∘ Height.up) Collar.lift
  let mid : ℝ → ℝ → ℝ := Height.mix (Collar.lift ∘ Height.down) (Collar.squeeze ∘ Collar.lift)
  let bot : ℝ → ℝ → ℝ := Height.mix Collar.squeeze (Collar.squeeze ∘ Collar.squeeze)
  have hid : ∀ u t : ℝ, t ≤ 0 → bot u t = t := fun u t ht => by
    simp only [bot, Height.mix, comp_apply, Collar.squeeze_of_nonpos ht]
    ring
  have htm : ∀ u s t, mid u t < top u s := fun u s t => mix_lt_mix
    (f₀ := Collar.lift ∘ Height.down) (f₁ := Collar.squeeze ∘ Collar.lift)
    (g₀ := Collar.lift ∘ Height.up) (g₁ := Collar.lift)
    (add_lt_add_right (Real.exp_lt_exp.2 ((Height.down_neg t).trans (Height.up_pos s))) 1)
    ((Collar.squeeze_lt_one _).trans (Collar.one_lt_lift s)) u
  have hmb : ∀ u s t, bot u t < mid u s := fun u s t => mix_lt_mix
    (f₀ := Collar.squeeze) (f₁ := Collar.squeeze ∘ Collar.squeeze)
    (g₀ := Collar.lift ∘ Height.down) (g₁ := Collar.squeeze ∘ Collar.lift)
    ((Collar.squeeze_lt_one t).trans (Collar.one_lt_lift _))
    (Collar.strictMono_squeeze ((Collar.squeeze_lt_one t).trans (Collar.one_lt_lift s))) u
  have hpush : ∀ p : F × ℝ, Collar.shrink e (Collar.outer e p) =
      e (p.1, Collar.squeeze (Collar.lift p.2)) :=
    fun p => Collar.push_apply h.2.1 Collar.squeeze (p.1, Collar.lift p.2)
  refine FramedSkein.mk_congr o a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u => Fin.append (Fin.append (fun i p => e ((b₁ i p).1, top u (b₁ i p).2))
        fun i p => e ((b₂ i p).1, mid u (b₂ i p).2)) fun i p => Collar.push e (bot u) (b₃ i p),
      finCongr (Nat.add_assoc _ _ _), fun _ => 1, ?_, fun u _ => ?_, fun _ => abs_one, ?_,
      fun i s t => ?_⟩))
  · refine contMDiff_append_family
      (G := fun u => Fin.append (fun i p => e ((b₁ i p).1, top u (b₁ i p).2))
        fun i p => e ((b₂ i p).1, mid u (b₂ i p).2))
      (G' := fun u i p => Collar.push e (bot u) (b₃ i p))
      (contMDiff_append_family (G := fun u i p => e ((b₁ i p).1, top u (b₁ i p).2))
        (G' := fun u i p => e ((b₂ i p).1, mid u (b₂ i p).2))
        (fun i => h.1.contMDiff.comp (Height.contMDiff_family_vector
          (Height.contDiff_mix cU cl) (Skein.contMDiff_const_family (hb₁.1 i))))
        fun i => h.1.contMDiff.comp (Height.contMDiff_family_vector
          (Height.contDiff_mix cD cM) (Skein.contMDiff_const_family (hb₂.1 i)))) fun i => ?_
    exact (Collar.contMDiff_push_family h.1 h.2.1 h.2.2.2
      (Φ := fun q => bot q.1 q.2) (Height.contDiff_mix cs cS) hid).comp
        ((contDiff_fst.contMDiff).prodMk ((hb₃.1 i).comp contDiff_snd.contMDiff))
  · exact isBandFamily_levels h (Height.contDiff_mix_apply cU cl u)
      (Height.deriv_mix_pos (cU.differentiable (by simp)) hdl dU Collar.deriv_lift_pos u)
      (Height.contDiff_mix_apply cD cM u)
      (Height.deriv_mix_pos (cD.differentiable (by simp)) (cM.differentiable (by simp)) dD dM u)
      (Height.contDiff_mix_apply cs cS u)
      (Height.deriv_mix_pos hds (cS.differentiable (by simp)) Collar.deriv_squeeze_pos dS u)
      (hid u) (htm u) (hmb u) hb₁ hb₂ hb₃
  · funext i p
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases <;> simp [top, mid, Height.mix_zero, Collar.outer]
    | right i =>
      have e0 : bot 0 = Collar.squeeze := funext fun t => Height.mix_zero _ _ t
      simp [e0, Collar.shrink]
  · induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i =>
        have hi : finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.castAdd n₃ (Fin.castAdd n₂ i)) =
            Fin.castAdd (n₂ + n₃) i := Fin.ext rfl
        simp [hi, top, Height.mix_one, Collar.outer]
      | right i =>
        have hi : finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.castAdd n₃ (Fin.natAdd n₁ i)) =
            Fin.natAdd n₁ (Fin.castAdd n₃ i) := Fin.ext rfl
        simp [hi, mid, Height.mix_one, hpush]
    | right i =>
      have hi : finCongr (Nat.add_assoc n₁ n₂ n₃) (Fin.natAdd (n₁ + n₂) i) =
          Fin.natAdd n₁ (Fin.natAdd n₂ i) := Fin.ext (Nat.add_assoc _ _ _)
      have e1 : bot 1 = Collar.squeeze ∘ Collar.squeeze := funext fun t => Height.mix_one _ _ t
      have hss : ∀ w, Collar.shrink e (Collar.shrink e w) =
          Collar.push e (Collar.squeeze ∘ Collar.squeeze) w :=
        fun w => Collar.push_push h.2.1 Collar.squeeze Collar.squeeze w
      simp [hi, e1, hss]

/-- Gluing into a collar is a homomorphism of algebras from the skein algebra of the surface to
the endomorphisms of the skein of the manifold. -/
theorem exists_algHom_collarAction (h : IsCollarOfEnd oF o e) :
    ∃ ρ : FramedSkeinAlgebra oF a z δ →ₐ[R] Module.End R (FramedSkein o a z δ),
      ρ.toLinearMap = collarAction a z δ h :=
  ⟨AlgHom.ofLinearMap (collarAction a z δ h) (collarAction_one a z δ h) (collarAction_mul a z δ h),
    rfl⟩

end SkeinStructure
