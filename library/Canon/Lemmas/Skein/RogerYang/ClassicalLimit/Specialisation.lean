/-
Setting `q ^ (1/2) = 1` in the skein module of arcs and links.
-/
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit

/-!
# Setting `q ^ (1/2) = 1`

A change of coefficients that is onto and sends `s` to `1` maps the skein module onto the classical
limit, with kernel the kernel of the change times the module.

## Main result

* `Skein.RogerYang.ClassicalLimit.exists_specialisation`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.RogerYang.ClassicalLimit

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (u : V → Rˣ)

/-- **Setting `q ^ (1/2) = 1`.**  Over any ring with a surjection onto `R` that sends `s` to `1`
and the variables of the punctures to those of `R`, the skein module maps onto the classical
limit, links to their classes, with kernel the kernel of the surjection times the module. -/
theorem exists_specialisation {R' : Type*} [CommRing R'] (f : R' →+* R)
    (hf : Function.Surjective f) (s : R'ˣ) (u' : V → R'ˣ) (hs : f s = 1)
    (hu : ∀ v, f (u' v) = u v) :
    ∃ π : SkeinModule o R' s u' →+ ClassicalLimit o R u, Function.Surjective π ∧
      (∀ r a, π (r • a) = f r • π a) ∧
      (∀ L, π (SkeinModule.mk o R' s u' L) = ClassicalLimit.mk o R u L) ∧
      ∀ a, π a = 0 ↔ a ∈ RingHom.ker f • (⊤ : Submodule R' (SkeinModule o R' s u')) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_skeinModule o R u
  have hm : ∀ (q : LinkClass V) (r : R') c,
      f (Finsupp.single q r c) = Finsupp.single q (f r) c := fun q r c =>
    (Finsupp.mapRange_apply (hf := map_zero f)).symm.trans
      (DFunLike.congr_fun Finsupp.mapRange_single c)
  have hs' : f ((s⁻¹ : R'ˣ) : R') = 1 := by
    have := congrArg f s.inv_mul
    rwa [map_mul, hs, mul_one, map_one] at this
  have hdesc : ∀ x ∈ Submodule.span R' (relators o R' s u'),
      x.mapRange f (map_zero f) ∈ Submodule.span R (relators o R (1 : Rˣ) u) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) |
        ⟨L, L', h, rfl⟩) | ⟨v, L, L', h, rfl⟩
      · refine Submodule.subset_span (.inl (.inl (.inl ⟨Lp, LA, LB, h, ?_⟩)))
        ext c
        simp [hs, hs', hm]
      · refine Submodule.subset_span (.inl (.inl (.inr ⟨v, Lp, Ll, Lr, h, ?_⟩)))
        ext c
        simp [hs, hs', hu, hm]
      · refine Submodule.subset_span (.inl (.inr ⟨L, L', h, ?_⟩))
        ext c
        simp [hs, hs', hm]
      · refine Submodule.subset_span (.inr ⟨v, L, L', h, ?_⟩)
        ext c
        simp [hs, hs', hm]
    | zero => rw [Finsupp.mapRange_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [Finsupp.mapRange_add (map_add f)]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [show (r • x).mapRange f (map_zero f) = f r • x.mapRange f (map_zero f) by ext c; simp]
      exact Submodule.smul_mem _ _ hx
  let g : SkeinModule o R' s u' →+ SkeinModule o R 1 u :=
    QuotientAddGroup.lift _
      ((Submodule.span R (relators o R (1 : Rˣ) u)).mkQ.toAddMonoidHom.comp
        (Finsupp.mapRange.addMonoidHom f.toAddMonoidHom))
      fun x hx => (Submodule.Quotient.mk_eq_zero _).2 (hdesc x hx)
  have hg : ∀ y : LinkClass V →₀ R', g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (y.mapRange f (map_zero f)) := fun _ => rfl
  have hgL : ∀ L, g (SkeinModule.mk o R' s u' L) = SkeinModule.mk o R 1 u L := fun L => by
    show Submodule.Quotient.mk ((Finsupp.single (LinkClass.mk L) (1 : R')).mapRange f (map_zero f)) =
      Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) (1 : R))
    rw [Finsupp.mapRange_single, map_one]
  have hgs : ∀ r x, g (r • x) = f r • g x := fun r x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine (hg (r • y)).trans ((congrArg Submodule.Quotient.mk ?_).trans
      ((Submodule.Quotient.mk_smul _ (f r) _).trans (congrArg (f r • ·) (hg y).symm)))
    ext c
    simp
  refine ⟨e.symm.toAddMonoidHom.comp g, fun a => ?_, fun r a => ?_, fun L => ?_, fun a => ?_⟩
  · induction a using ClassicalLimit.induction_on with
    | mk L => exact ⟨_, e.symm_apply_eq.2 ((hgL L).trans (he L).symm)⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩
    | smul r a ha =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨r', rfl⟩ := hf r
      exact ⟨r' • x, by simp [hgs]⟩
  · simp [hgs]
  · exact e.symm_apply_eq.2 ((hgL L).trans (he L).symm)
  · show e.symm (g a) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [hg] at h
      replace h := (Submodule.Quotient.mk_eq_zero _).1 h
      have hlift : ∀ x ∈ Submodule.span R (relators o R (1 : Rˣ) u),
          ∃ z ∈ Submodule.span R' (relators o R' s u'), z.mapRange f (map_zero f) = x := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ((⟨Lp, LA, LB, h, rfl⟩ | ⟨v, Lp, Ll, Lr, h, rfl⟩) |
            ⟨L, L', h, rfl⟩) | ⟨v, L, L', h, rfl⟩
          · refine ⟨_, Submodule.subset_span (.inl (.inl (.inl ⟨Lp, LA, LB, h, rfl⟩))), ?_⟩
            ext c
            simp [hs, hs', hm]
          · refine ⟨_, Submodule.subset_span (.inl (.inl (.inr ⟨v, Lp, Ll, Lr, h, rfl⟩))), ?_⟩
            ext c
            simp [hs, hs', hu, hm]
          · refine ⟨_, Submodule.subset_span (.inl (.inr ⟨L, L', h, rfl⟩)), ?_⟩
            ext c
            simp [hs, hs', hm]
          · refine ⟨_, Submodule.subset_span (.inr ⟨v, L, L', h, rfl⟩), ?_⟩
            ext c
            simp [hs, hs', hm]
        | zero => exact ⟨0, zero_mem _, Finsupp.mapRange_zero⟩
        | add x y _ _ hx hy =>
          obtain ⟨z, hz, rfl⟩ := hx
          obtain ⟨z', hz', rfl⟩ := hy
          exact ⟨z + z', add_mem hz hz', Finsupp.mapRange_add (map_add f) _ _⟩
        | smul r x _ hx =>
          obtain ⟨z, hz, rfl⟩ := hx
          obtain ⟨r', rfl⟩ := hf r
          exact ⟨r' • z, Submodule.smul_mem _ _ hz, by ext c; simp⟩
      obtain ⟨z, hz, hzy⟩ := hlift _ h
      have hyz : (Submodule.Quotient.mk y : SkeinModule o R' s u') =
          Submodule.Quotient.mk (y - z) := by
        refine (Submodule.Quotient.eq _).2 ?_
        rw [sub_sub_cancel]
        exact hz
      show Submodule.Quotient.mk y ∈ _
      rw [hyz, ← Finsupp.sum_single (y - z)]
      show (Submodule.span R' (relators o R' s u')).mkQ ((y - z).sum Finsupp.single) ∈ _
      rw [map_finsuppSum]
      refine Submodule.sum_mem (RingHom.ker f • (⊤ : Submodule R' (SkeinModule o R' s u')))
        fun c _ => ?_
      show (Submodule.span R' (relators o R' s u')).mkQ (Finsupp.single c ((y - z) c)) ∈ _
      rw [← Finsupp.smul_single_one, LinearMap.map_smul]
      refine Submodule.smul_mem_smul (M := SkeinModule o R' s u') ?_ Submodule.mem_top
      rw [RingHom.mem_ker, Finsupp.sub_apply, map_sub, sub_eq_zero]
      exact (DFunLike.congr_fun hzy c).symm
    · exact Submodule.smul_induction_on h
        (fun r hr x _ => by rw [hgs, RingHom.mem_ker.1 hr, zero_smul])
        fun x y hx hy => by rw [map_add, hx, hy, add_zero]

end Skein.RogerYang.ClassicalLimit
