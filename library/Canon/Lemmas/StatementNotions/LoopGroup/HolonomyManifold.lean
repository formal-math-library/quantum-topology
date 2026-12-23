/-
Holonomy manifolds of loop group spaces of several models.
-/
import Canon.Geometry.Manifold.LoopGroup.LoopManifold
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Lemmas.Manifold.SubmersionSection
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.StatementNotions.LoopGroup.HolonomyProjection

/-!
# Holonomy manifolds of loop group spaces of several models

A map with the properties of the projection presents a family of quasi-Hamiltonian spaces as the
holonomy manifold.  The projection has smooth local sections, so two holonomy manifolds of one
space are isomorphic in each dimension.

## Main results

* `StatementNotions.LoopGroup.isHolonomyManifold_of_map`: holonomy manifolds from a projection.
* `StatementNotions.LoopGroup.isIsomorphic_of_isHolonomyManifold`: they are unique.
* `StatementNotions.LoopGroup.isIsomorphic_of_sigma`: isomorphisms descend to them.
-/

noncomputable section

open Set Function Filter LieGroup Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff

universe v

namespace StatementNotions.LoopGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}
  {N N' : HamiltonianLoopManifold.{v} m s} {M M' : (d : ℕ) → QuasiHamiltonianSpace.{v} m d}

/-- A map with the properties of the projection presents the family as the holonomy manifold. -/
theorem isHolonomyManifold_of_map {q : N.carrier → Σ d, (M d).carrier} (hsurj : Surjective q)
    (heq : ∀ x y, q x = q y ↔ ∃ γ ∈ SobolevLoop.basedSubgroup E G s, γ • x = y)
    (hsmul : ∀ (γ : SobolevLoop E G s) x, q (γ • x) = γ (0 : AddCircle (1 : ℝ)) • q x)
    (hmom : ∀ x, (M (q x).1).momentMap (q x).2 = loopHolonomy (N.momentMap x) 1)
    (hloc : ∀ (i : ℕ) (x : (N.part i).carrier),
      ∃ (d : ℕ) (f : (N.part i).carrier → (M d).carrier),
        (∀ᶠ z in 𝓝 x, q ⟨i, z⟩ = ⟨d, f z⟩) ∧
          ContMDiffAt 𝓘(ℝ, (N.part i).Model) (𝓡 d) ∞ f x ∧
            Surjective (mfderiv 𝓘(ℝ, (N.part i).Model) (𝓡 d) f x) ∧
              Manifold.pullback 𝓘(ℝ, (N.part i).Model) (𝓡 d) f (M d).form x =
                (N.part i).form x + Manifold.pullback 𝓘(ℝ, (N.part i).Model)
                  𝓘(ℝ, LoopConnection E s) (N.part i).momentMap (loopConnectionForm m) x) :
    N.IsHolonomyManifold M := by
  have hmap : ∀ x, map q (𝓝 x) = 𝓝 (q x) := by
    rintro ⟨i, x⟩
    obtain ⟨d, f, hf, hfs, hfd, -⟩ := hloc i x
    have hx : q ⟨i, x⟩ = ⟨d, f x⟩ := hf.self_of_nhds
    rw [Sigma.nhds_mk, map_map, hx, Sigma.nhds_mk,
      ← Manifold.map_nhds_eq_of_surjective_mfderiv (hfs.of_le (by simp)) hfd
        BoundarylessManifold.isInteriorPoint, map_map]
    exact map_congr hf
  obtain ⟨e, he⟩ := exists_homeomorph_holonomyQuotient
    (continuous_iff_continuousAt.2 fun x => (hmap x).le)
    (isOpenMap_iff_nhds_le.2 fun x => (hmap x).ge) hsurj heq
  obtain rfl : (fun x => e (Quotient.mk _ x)) = q := funext he
  exact ⟨e, hsmul, hmom, fun x => hloc x.1 x.2⟩

/-- Holonomy manifolds of the pieces, the dimension of each given by its place, make the holonomy
manifold of the space. -/
theorem isHolonomyManifold_of_forall
    (h : ∀ d, ∃ q : (N.part d).carrier → (M d).carrier, (M d).IsHolonomyManifoldOf (N.part d) q) :
    N.IsHolonomyManifold M := by
  choose q hq using h
  refine isHolonomyManifold_of_map (q := fun x => ⟨x.1, q x.1 x.2⟩) ?_ ?_
    (fun γ x => congrArg (Sigma.mk x.1) ((hq x.1).1.map_smul γ x.2))
    (fun x => (hq x.1).1.momentMap_eq x.2) fun d x => ⟨d, q d, Eventually.of_forall fun _ => rfl,
      (hq d).1.contMDiff x, (hq d).1.surjective_mfderiv x, congrFun (hq d).2 x⟩
  · rintro ⟨d, p⟩
    obtain ⟨x, rfl⟩ := (hq d).1.surjective p
    exact ⟨⟨d, x⟩, rfl⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩
    refine ⟨fun h => ?_, fun ⟨γ, hγ, h⟩ => ?_⟩
    · obtain rfl : i = j := congrArg Sigma.fst h
      obtain ⟨γ, hγ, rfl⟩ := ((hq i).1.eq_iff x y).1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      exact ⟨γ, hγ, rfl⟩
    · obtain rfl : i = j := congrArg Sigma.fst h
      exact congrArg (Sigma.mk i) (((hq i).1.eq_iff x y).2
        ⟨γ, hγ, eq_of_heq (Sigma.mk.inj_iff.1 h).2⟩)

/-- A continuous map that is near each point a smooth submersion of a piece to one of the manifolds
has a smooth section near each of its values. -/
theorem exists_section {q : N.carrier → Σ d, (M d).carrier} (hq : Continuous q)
    (hloc : ∀ (i : ℕ) (x : (N.part i).carrier),
      ∃ (d : ℕ) (f : (N.part i).carrier → (M d).carrier),
        (∀ᶠ z in 𝓝 x, q ⟨i, z⟩ = ⟨d, f z⟩) ∧
          ContMDiffAt 𝓘(ℝ, (N.part i).Model) (𝓡 d) ∞ f x ∧
            Surjective (mfderiv 𝓘(ℝ, (N.part i).Model) (𝓡 d) f x))
    {i d : ℕ} {x : (N.part i).carrier} {p : (M d).carrier} (hx : q ⟨i, x⟩ = ⟨d, p⟩) :
    ∃ σ : (M d).carrier → (N.part i).carrier, σ p = x ∧
      ContMDiffAt (𝓡 d) 𝓘(ℝ, (N.part i).Model) ∞ σ p ∧ ∀ᶠ z in 𝓝 p, q ⟨i, σ z⟩ = ⟨d, z⟩ := by
  have hinj : ∀ {a b : (M d).carrier}, (⟨d, a⟩ : Σ d, (M d).carrier) = ⟨d, b⟩ → a = b :=
    fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  let V : Opens (N.part i).carrier := ⟨{z | q ⟨i, z⟩ ∈ range (Sigma.mk d)},
    isOpen_range_sigmaMk.preimage (hq.comp continuous_sigmaMk)⟩
  choose F hF using fun z : V => z.2
  have hrep : ∀ z : V, ∃ f : (N.part i).carrier → (M d).carrier, F =ᶠ[𝓝 z] f ∘ Subtype.val ∧
      ContMDiffAt 𝓘(ℝ, (N.part i).Model) (𝓡 d) ∞ f z ∧
        Surjective (mfderiv 𝓘(ℝ, (N.part i).Model) (𝓡 d) f z) := fun z => by
    obtain ⟨d', f, hf, hfs⟩ := hloc i z
    obtain rfl : d' = d := congrArg Sigma.fst (hf.self_of_nhds.symm.trans (hF z).symm)
    exact ⟨f, (continuous_subtype_val.continuousAt.eventually hf).mono fun w hw =>
      hinj ((hF w).trans hw), hfs⟩
  have hFs : ContMDiff 𝓘(ℝ, (N.part i).Model) (𝓡 d) ∞ F := fun z => by
    obtain ⟨f, hf, hfs, -⟩ := hrep z
    exact (hfs.comp z (contMDiff_subtype_val z)).congr_of_eventuallyEq hf
  have hxV : x ∈ V := ⟨p, hx.symm⟩
  have hFx : F ⟨x, hxV⟩ = p := hinj ((hF _).trans hx)
  obtain ⟨g, hg, hgs, hFg⟩ := Manifold.exists_contMDiffAt_section_of_finiteDimensional hFs
    (p := ⟨x, hxV⟩) (by
      obtain ⟨f, hf, hfs, hfd⟩ := hrep ⟨x, hxV⟩
      rw [hf.mfderiv_eq, mfderiv_comp _ (hfs.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)),
        Manifold.mfderiv_opens_subtype_val]
      exact hfd)
  rw [hFx] at hg hgs hFg
  exact ⟨fun z => (g z : (N.part i).carrier), congrArg Subtype.val hg,
    (contMDiff_subtype_val _).comp p hgs.self_of_nhds,
    hFg.mono fun z hz => (hF (g z)).symm.trans (congrArg (Sigma.mk d) hz)⟩

/-- The value of a pull-back along a composite at one point. -/
theorem pullback_comp_apply_apply {F F' F'' H H' H'' : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedAddCommGroup F'']
    [NormedSpace ℝ F''] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ F H} {I' : ModelWithCorners ℝ F' H'} {I'' : ModelWithCorners ℝ F'' H''}
    {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A] [TopologicalSpace B]
    [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C] {f : A → B} {g : B → C} {x : A}
    (hg : MDifferentiableAt I' I'' g (f x)) (hf : MDifferentiableAt I I' f x)
    (τ : (z : C) → TangentSpace I'' z [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → TangentSpace I x) :
    Manifold.pullback I I'' (g ∘ f) τ x u =
      Manifold.pullback I' I'' g τ (f x) fun k => mfderiv I I' f x (u k) := by
  rw [Manifold.pullback_apply, mfderiv_comp x hg hf]
  rfl

/-- A map between two holonomy manifolds of one space that commutes with the projections is smooth
and pulls back the two-form. -/
theorem exists_transition {e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, (M d).carrier}
    {q' : N.carrier → Σ d, (M' d).carrier}
    (hloc : ∀ (i : ℕ) (x : (N.part i).carrier),
      ∃ (d : ℕ) (f : (N.part i).carrier → (M d).carrier),
        (∀ᶠ z in 𝓝 x, e (Quotient.mk _ ⟨i, z⟩) = ⟨d, f z⟩) ∧
          ContMDiffAt 𝓘(ℝ, (N.part i).Model) (𝓡 d) ∞ f x ∧
            Surjective (mfderiv 𝓘(ℝ, (N.part i).Model) (𝓡 d) f x) ∧
              Manifold.pullback 𝓘(ℝ, (N.part i).Model) (𝓡 d) f (M d).form x =
                (N.part i).form x + Manifold.pullback 𝓘(ℝ, (N.part i).Model)
                  𝓘(ℝ, LoopConnection E s) (N.part i).momentMap (loopConnectionForm m) x)
    (hloc' : ∀ (i : ℕ) (x : (N.part i).carrier),
      ∃ (d : ℕ) (f : (N.part i).carrier → (M' d).carrier),
        (∀ᶠ z in 𝓝 x, q' ⟨i, z⟩ = ⟨d, f z⟩) ∧
          ContMDiffAt 𝓘(ℝ, (N.part i).Model) (𝓡 d) ∞ f x ∧
            Surjective (mfderiv 𝓘(ℝ, (N.part i).Model) (𝓡 d) f x) ∧
              Manifold.pullback 𝓘(ℝ, (N.part i).Model) (𝓡 d) f (M' d).form x =
                (N.part i).form x + Manifold.pullback 𝓘(ℝ, (N.part i).Model)
                  𝓘(ℝ, LoopConnection E s) (N.part i).momentMap (loopConnectionForm m) x)
    {g : (Σ d, (M d).carrier) → Σ d, (M' d).carrier} (hg : ∀ x, g (e (Quotient.mk _ x)) = q' x)
    (d : ℕ) (p : (M d).carrier) :
    ∃ (d' : ℕ) (f : (M d).carrier → (M' d').carrier), (∀ᶠ z in 𝓝 p, g ⟨d, z⟩ = ⟨d', f z⟩) ∧
      ContMDiffAt (𝓡 d) (𝓡 d') ∞ f p ∧
        Manifold.pullback (𝓡 d) (𝓡 d') f (M' d').form p = (M d).form p := by
  obtain ⟨⟨i, x⟩, hx⟩ := Quotient.mk_surjective (e.symm ⟨d, p⟩)
  replace hx : e (Quotient.mk _ ⟨i, x⟩) = ⟨d, p⟩ := by rw [hx, e.apply_symm_apply]
  obtain ⟨σ, hσ, hσs, hσq⟩ := exists_section (q := fun x => e (Quotient.mk _ x))
    (e.continuous.comp continuous_quotient_mk')
    (fun i x => let ⟨d, f, h₁, h₂, h₃, _⟩ := hloc i x; ⟨d, f, h₁, h₂, h₃⟩) hx
  obtain ⟨d₁, f₁, hf₁, hfs₁, -, hω₁⟩ := hloc i x
  obtain rfl : d₁ = d := congrArg Sigma.fst (hf₁.self_of_nhds.symm.trans hx)
  obtain ⟨d', f, hf, hfs, -, hω⟩ := hloc' i x
  have hinj : ∀ {a b : (M d₁).carrier}, (⟨d₁, a⟩ : Σ d, (M d).carrier) = ⟨d₁, b⟩ → a = b :=
    fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hσc : Tendsto σ (𝓝 p) (𝓝 x) := hσ ▸ hσs.continuousAt
  refine ⟨d', f ∘ σ, ?_, ContMDiffAt.comp p (hσ.symm ▸ hfs) hσs, ?_⟩
  · filter_upwards [hσq, hσc.eventually hf] with z hz hz'
    rw [← hz, hg, hz']
    rfl
  have hid : f₁ ∘ σ =ᶠ[𝓝 p] id := by
    filter_upwards [hσq, hσc.eventually hf₁] with z hz hz'
    exact hinj (hz'.symm.trans hz)
  subst hσ
  have hd : MDifferentiableAt (𝓡 d₁) 𝓘(ℝ, (N.part i).Model) σ p := hσs.mdifferentiableAt (by simp)
  ext u
  rw [pullback_comp_apply_apply (hfs.mdifferentiableAt (by simp)) hd, hω, ← hω₁,
    ← pullback_comp_apply_apply (hfs₁.mdifferentiableAt (by simp)) hd, Manifold.pullback_apply,
    hid.mfderiv_eq, hid.self_of_nhds, mfderiv_id]
  rfl

omit [CompactSpace G] [T2Space G] in
/-- A bijection of disjoint unions that is smooth near each point, with its inverse, keeps the
dimension. -/
theorem fst_eq_of_smooth {g : (Σ d, (M d).carrier) ≃ Σ d, (M' d).carrier}
    (hg : ∀ (d : ℕ) (p : (M d).carrier), ∃ (d' : ℕ) (f : (M d).carrier → (M' d').carrier),
      (∀ᶠ z in 𝓝 p, g ⟨d, z⟩ = ⟨d', f z⟩) ∧ ContMDiffAt (𝓡 d) (𝓡 d') ∞ f p)
    (hg' : ∀ (d : ℕ) (p : (M' d).carrier), ∃ (d' : ℕ) (f : (M' d).carrier → (M d').carrier),
      (∀ᶠ z in 𝓝 p, g.symm ⟨d, z⟩ = ⟨d', f z⟩) ∧ ContMDiffAt (𝓡 d) (𝓡 d') ∞ f p)
    (p : Σ d, (M d).carrier) : (g p).1 = p.1 := by
  obtain ⟨d, p⟩ := p
  obtain ⟨d', f, hf, hfs⟩ := hg d p
  obtain ⟨d'', f', hf', hfs'⟩ := hg' d' (f p)
  have hp : g ⟨d, p⟩ = ⟨d', f p⟩ := hf.self_of_nhds
  have hp' : (⟨d, p⟩ : Σ d, (M d).carrier) = ⟨d'', f' (f p)⟩ := by
    rw [← hf'.self_of_nhds, ← hp, g.symm_apply_apply]
  obtain rfl : d = d'' := congrArg Sigma.fst hp'
  have hinj : ∀ {a b : (M d).carrier}, (⟨d, a⟩ : Σ d, (M d).carrier) = ⟨d, b⟩ → a = b :=
    fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hinj' : ∀ {a b : (M' d').carrier}, (⟨d', a⟩ : Σ d, (M' d).carrier) = ⟨d', b⟩ → a = b :=
    fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hpp : f' (f p) = p := (hinj hp').symm
  have hl : f' ∘ f =ᶠ[𝓝 p] id := by
    filter_upwards [hf, hfs.continuousAt.eventually hf'] with z hz hz'
    exact hinj (by rw [← hz, g.symm_apply_apply] at hz'; exact hz'.symm)
  have hr : f ∘ f' =ᶠ[𝓝 (f p)] id := by
    have hf₁ : ∀ᶠ z in 𝓝 (f' (f p)), g ⟨d, z⟩ = ⟨d', f z⟩ := by rwa [hpp]
    filter_upwards [hf', hfs'.continuousAt.eventually hf₁] with z hz hz'
    exact hinj' (by rw [← hz, g.apply_symm_apply] at hz'; exact hz'.symm)
  have hd := hfs.mdifferentiableAt (by simp)
  have hd' := hfs'.mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d') := mfderiv (𝓡 d) (𝓡 d') f p
  let D' : EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    mfderiv (𝓡 d') (𝓡 d) f' (f p)
  have hD : ∀ u, D' (D u) = u := fun u => by
    have h := mfderiv_comp_apply p hd' hd u
    rw [hl.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  have hD' : ∀ u, D (D' u) = u := fun u => by
    have h := mfderiv_comp_apply_of_eq (g := f) (f := f') (f p) hd hd' hpp u
    rw [hr.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  have hfin := LinearEquiv.finrank_eq
    { D.toLinearMap with invFun := D', left_inv := hD, right_inv := hD' }
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hfin
  exact (congrArg Sigma.fst hp).trans hfin.symm

/-- **Holonomy manifolds are unique**: two holonomy manifolds of one space are isomorphic in each
dimension. -/
theorem isIsomorphic_of_isHolonomyManifold (h : N.IsHolonomyManifold M)
    (h' : N.IsHolonomyManifold M') (d : ℕ) : (M d).IsIsomorphic (M' d) := by
  obtain ⟨e, hs, hm, hl⟩ := h
  obtain ⟨e', hs', hm', hl'⟩ := h'
  let g : (Σ d, (M d).carrier) ≃ Σ d, (M' d).carrier := (e.symm.trans e').toEquiv
  have hg : ∀ x, g (e (Quotient.mk _ x)) = e' (Quotient.mk _ x) := fun x =>
    congrArg e' (e.symm_apply_apply _)
  have hg' : ∀ x, g.symm (e' (Quotient.mk _ x)) = e (Quotient.mk _ x) := fun x =>
    congrArg e (e'.symm_apply_apply _)
  have ht := exists_transition (fun i x => hl ⟨i, x⟩) (fun i x => hl' ⟨i, x⟩) hg
  have ht' := exists_transition (fun i x => hl' ⟨i, x⟩) (fun i x => hl ⟨i, x⟩) hg'
  have hx : ∀ p, ∃ x : N.carrier, e (Quotient.mk _ x) = p := fun p =>
    (Quotient.mk_surjective (e.symm p)).imp fun x hx => by rw [hx, e.apply_symm_apply]
  have hfst := fst_eq_of_smooth
    (fun d p => let ⟨d', f, h₁, h₂, _⟩ := ht d p; ⟨d', f, h₁, h₂⟩)
    fun d p => let ⟨d', f, h₁, h₂, _⟩ := ht' d p; ⟨d', f, h₁, h₂⟩
  have hfst' : ∀ p, (g.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← g.apply_symm_apply p]
    exact (hfst _).symm
  have hinj : ∀ {d : ℕ} {a b : (M d).carrier},
      (⟨d, a⟩ : Σ d, (M d).carrier) = ⟨d, b⟩ → a = b := fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hinj' : ∀ {d : ℕ} {a b : (M' d).carrier},
      (⟨d, a⟩ : Σ d, (M' d).carrier) = ⟨d, b⟩ → a = b := fun h =>
    eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hex : ∀ p : (M d).carrier, ∃ p' : (M' d).carrier, g ⟨d, p⟩ = ⟨d, p'⟩ := fun p => by
    have h := hfst ⟨d, p⟩
    generalize g ⟨d, p⟩ = a at h ⊢
    obtain ⟨k, a⟩ := a
    obtain rfl : k = d := h
    exact ⟨a, rfl⟩
  have hex' : ∀ p' : (M' d).carrier, ∃ p : (M d).carrier, g.symm ⟨d, p'⟩ = ⟨d, p⟩ := fun p' => by
    have h := hfst' ⟨d, p'⟩
    generalize g.symm ⟨d, p'⟩ = a at h ⊢
    obtain ⟨k, a⟩ := a
    obtain rfl : k = d := h
    exact ⟨a, rfl⟩
  choose F hF using hex
  choose F' hF' using hex'
  have hloc : ∀ p, ContMDiffAt (𝓡 d) (𝓡 d) ∞ F p ∧
      Manifold.pullback (𝓡 d) (𝓡 d) F (M' d).form p = (M d).form p := fun p => by
    obtain ⟨d', f, hf, hfs, hω⟩ := ht d p
    obtain rfl : d' = d := congrArg Sigma.fst (hf.self_of_nhds.symm.trans (hF p))
    have hev : F =ᶠ[𝓝 p] f := hf.mono fun z hz => hinj' ((hF z).symm.trans hz)
    refine ⟨hfs.congr_of_eventuallyEq hev, ?_⟩
    rw [← hω]
    ext u
    rw [Manifold.pullback_apply, Manifold.pullback_apply, hev.mfderiv_eq, hev.self_of_nhds]
  have hloc' : ContMDiff (𝓡 d) (𝓡 d) ∞ F' := fun p => by
    obtain ⟨d', f, hf, hfs, -⟩ := ht' d p
    obtain rfl : d' = d := congrArg Sigma.fst (hf.self_of_nhds.symm.trans (hF' p))
    exact hfs.congr_of_eventuallyEq (hf.mono fun z hz => hinj ((hF' z).symm.trans hz))
  let φ : (M d).carrier ≃ₘ⟮𝓡 d, 𝓡 d⟯ (M' d).carrier :=
    { toFun := F
      invFun := F'
      left_inv := fun p => hinj (by rw [← hF', ← hF, g.symm_apply_apply])
      right_inv := fun p => hinj' (by rw [← hF, ← hF', g.apply_symm_apply])
      contMDiff_toFun := fun p => (hloc p).1
      contMDiff_invFun := hloc' }
  refine ⟨φ, fun k p => hinj' ?_, funext fun p => (hloc p).2, fun p => ?_⟩
  · obtain ⟨c, -, hc⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
    obtain ⟨x, hxp⟩ := hx ⟨d, p⟩
    have h1 : g (e (Quotient.mk _ (c k • x))) = k • g ⟨d, p⟩ := by
      rw [hg, hs', hc, ← hg, hxp]
    rw [hs, hc, hxp] at h1
    exact (hF (k • p)).symm.trans (h1.trans (congrArg (k • ·) (hF p)))
  · obtain ⟨x, hxp⟩ := hx ⟨d, p⟩
    have h1 := hm x
    have h2 := hm' x
    rw [← hg, hxp, hF] at h2
    rw [hxp] at h1
    exact h2.trans h1.symm

/-- A family isomorphic to a holonomy manifold is one. -/
theorem isHolonomyManifold_of_isIsomorphic (h : N.IsHolonomyManifold M)
    (hM : ∀ d, (M d).IsIsomorphic (M' d)) : N.IsHolonomyManifold M' := by
  obtain ⟨e, hs, hm, hl⟩ := h
  choose ψ hψs hψω hψm using hM
  let g : (Σ d, (M d).carrier) ≃ Σ d, (M' d).carrier := Equiv.sigmaCongrRight fun d => (ψ d).toEquiv
  refine isHolonomyManifold_of_map (q := fun x => g (e (Quotient.mk _ x)))
    (g.surjective.comp (e.surjective.comp Quotient.mk_surjective))
    (fun x y => by rw [g.injective.eq_iff, e.injective.eq_iff, mk_eq_mk_iff])
    (fun γ x => by rw [hs]; exact congrArg (Sigma.mk _) (hψs _ _ _))
    (fun x => (hψm _ _).trans (hm x)) fun i x => ?_
  obtain ⟨d, f, hf, hfs, hfd, hω⟩ := hl ⟨i, x⟩
  have hψd := (ψ d).mdifferentiable (by simp) (f x)
  refine ⟨d, ψ d ∘ f, hf.mono fun z hz => congrArg g hz, (ψ d).contMDiff.contMDiffAt.comp x hfs,
    ?_, ?_⟩
  · rw [mfderiv_comp x hψd (hfs.mdifferentiableAt (by simp))]
    exact ((ψ d).mfderivToContinuousLinearEquiv (by simp) (f x)).surjective.comp hfd
  · rw [← hω, ← hψω]
    ext u
    rw [pullback_comp_apply_apply hψd (hfs.mdifferentiableAt (by simp))]
    rfl

/-- A holonomy manifold of a space is one of every isomorphic space. -/
theorem isHolonomyManifold_congr (hN : N.IsIsomorphic N') (h : N.IsHolonomyManifold M) :
    N'.IsHolonomyManifold M := by
  obtain ⟨φ, hφs, hφm, hφ, hφ'⟩ := hN
  obtain ⟨e, hs, hm, hl⟩ := h
  have hφs' : ∀ (γ : SobolevLoop E G s) y, φ.symm (γ • y) = γ • φ.symm y := fun γ y =>
    φ.injective (by rw [φ.apply_symm_apply, hφs, φ.apply_symm_apply])
  have hφm' : ∀ y, N.momentMap (φ.symm y) = N'.momentMap y := fun y => by
    rw [← hφm, φ.apply_symm_apply]
  refine isHolonomyManifold_of_map (q := fun y => e (Quotient.mk _ (φ.symm y)))
    (e.surjective.comp (Quotient.mk_surjective.comp φ.symm.surjective)) (fun x y => ?_)
    (fun γ y => ?_) (fun y => ?_) fun j y => ?_
  · rw [e.injective.eq_iff, mk_eq_mk_iff]
    simp only [← hφs', φ.symm.injective.eq_iff]
  · rw [hφs', hs]
  · rw [hm, hφm']
  obtain ⟨i, g, hg, hgs, hgω⟩ : ∃ (i : ℕ) (g : (N'.part j).carrier → (N.part i).carrier),
      (∀ᶠ z in 𝓝 y, φ.symm ⟨j, z⟩ = ⟨i, g z⟩) ∧
        ContMDiffAt 𝓘(ℝ, (N'.part j).Model) 𝓘(ℝ, (N.part i).Model) ∞ g y ∧
          Manifold.pullback 𝓘(ℝ, (N'.part j).Model) 𝓘(ℝ, (N.part i).Model) g (N.part i).form y =
            (N'.part j).form y := ⟨_, hφ' j y⟩
  have hy : φ ⟨i, g y⟩ = ⟨j, y⟩ := by rw [← hg.self_of_nhds, φ.apply_symm_apply]
  obtain ⟨j', g', hg', hgs'⟩ : ∃ (j' : ℕ) (g' : (N.part i).carrier → (N'.part j').carrier),
      (∀ᶠ z in 𝓝 (g y), φ ⟨i, z⟩ = ⟨j', g' z⟩) ∧
        ContMDiffAt 𝓘(ℝ, (N.part i).Model) 𝓘(ℝ, (N'.part j').Model) ∞ g' (g y) :=
    let ⟨g', h₁, h₂, _⟩ := hφ i (g y)
    ⟨_, g', h₁, h₂⟩
  obtain rfl : j' = j := congrArg Sigma.fst (hg'.self_of_nhds.symm.trans hy)
  have hinj : ∀ {a b : (N.part i).carrier}, (⟨i, a⟩ : N.carrier) = ⟨i, b⟩ → a = b :=
    fun h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  have hgy : g' (g y) = y := eq_of_heq (Sigma.mk.inj_iff.1 (hg'.self_of_nhds.symm.trans hy)).2
  have hid : g ∘ g' =ᶠ[𝓝 (g y)] id := by
    have hg₁ : ∀ᶠ z in 𝓝 (g' (g y)), φ.symm ⟨j', z⟩ = ⟨i, g z⟩ := by rwa [hgy]
    filter_upwards [hg', hgs'.continuousAt.eventually hg₁] with z hz hz'
    exact hinj (by rw [← hz, φ.symm_apply_apply] at hz'; exact hz'.symm)
  have hgd : MDifferentiableAt 𝓘(ℝ, (N'.part j').Model) 𝓘(ℝ, (N.part i).Model) g y :=
    hgs.mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv 𝓘(ℝ, (N'.part j').Model) 𝓘(ℝ, (N.part i).Model) g y) :=
      fun u => by
    have h := mfderiv_comp_apply_of_eq (g := g) (f := g') (g y) hgd
      (hgs'.mdifferentiableAt (by simp)) hgy u
    rw [hid.mfderiv_eq, mfderiv_id] at h
    exact ⟨_, h.symm⟩
  obtain ⟨d, f, hf, hfs, hfd, hω⟩ := hl ⟨i, g y⟩
  refine ⟨d, f ∘ g, ?_, hfs.comp y hgs, ?_, ?_⟩
  · filter_upwards [hg, hgs.continuousAt.eventually hf] with z hz hz'
    rw [hz, hz']
    rfl
  · rw [mfderiv_comp y (hfs.mdifferentiableAt (by simp)) hgd]
    exact hfd.comp hsurj
  have hΨ : (N'.part j').momentMap =ᶠ[𝓝 y] (N.part i).momentMap ∘ g := hg.mono fun z hz => by
    have h := hφm' ⟨j', z⟩
    rw [hz] at h
    exact h.symm
  ext u
  rw [pullback_comp_apply_apply (hfs.mdifferentiableAt (by simp)) hgd, hω, ← hgω]
  refine congrArg₂ (fun a b : ℝ => a + b) (Manifold.pullback_apply _ _ _ _).symm ?_
  refine (pullback_comp_apply_apply (((N.part i).isHamiltonian.contMDiff_momentMap
    (g y)).mdifferentiableAt (by simp)) hgd (loopConnectionForm m) u).symm.trans
      ((Manifold.pullback_apply _ _ _ _).trans (Eq.trans ?_ (Manifold.pullback_apply _ _ _ _).symm))
  rw [hΨ.mfderiv_eq, hΨ.self_of_nhds]

/-- **An isomorphism of disjoint unions respects dimension and descends**: isomorphic spaces have
isomorphic holonomy manifolds in each dimension. -/
theorem isIsomorphic_of_sigma (hN : N.IsIsomorphic N') (h : N.IsHolonomyManifold M)
    (h' : N'.IsHolonomyManifold M') (d : ℕ) : (M d).IsIsomorphic (M' d) :=
  isIsomorphic_of_isHolonomyManifold (isHolonomyManifold_congr hN h) h' d

end StatementNotions.LoopGroup

end
