import Canon.Lemmas.Soergel.KoszulQuotient
import Canon.Lemmas.Soergel.Singular.Homotopy
import Canon.Soergel.Singular.Hochschild

/-!
# Termwise Hochschild homology as a functor of the complex

A chain map of bidegree `(s, 0)` induces a map on the homology of the termwise Hochschild
homology that raises the internal degree by `s`.  Homotopic maps induce the same map, so homotopy
equivalent complexes have the same homology; a complex split into shifted copies of another has
the product of its homologies.

## Main definitions

* `Soergel.GradedBimoduleComplex.termwiseMap`.

## Main results

* `Soergel.GradedBimoduleComplex.termwiseMap_eq_of_homotopy`.
* `Soergel.GradedBimoduleComplex.HtpyEquiv.nonempty_termwiseHomology_equiv`.
* `Soergel.GradedBimoduleComplex.nonempty_termwiseHomology_equiv_pi`.
-/

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

variable {k : Type} [CommRing k] {N : ℕ} {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
  {M P Q : GradedBimoduleComplex k wl wr} (el : Fin N → ι) (er : Fin N → κ)
  {s t : ℤ} {f : M.carrier →ₗ[k] P.carrier}

/-- A bimodule map moves the Koszul chains by its bidegree. -/
theorem IsBimodHom.compLeft_mem_hochschildChains (hf : IsBimodHom M P s t f) {l p q b b' : ℤ}
    (hq : p + s = q) (hb : b + t = b') {g : Finset (Fin N) → M.carrier}
    (hg : g ∈ M.hochschildChains el l p b) :
    f.compLeft (Finset (Fin N)) g ∈ P.hochschildChains el l q b' := by
  subst hq hb
  rw [mem_hochschildChains] at hg ⊢
  refine fun I => ⟨fun hI => ?_, fun hI => by simp [(hg I).2 hI]⟩
  have := hf.mem _ _ _ ((hg I).1 hI)
  rwa [show p - ∑ u ∈ I, wl (el u) + s = p + s - ∑ u ∈ I, wl (el u) by ring] at this

/-- A bimodule map commutes with the Koszul differential. -/
theorem IsBimodHom.hochschildDiff_compLeft (hf : IsBimodHom M P s t f)
    (g : Finset (Fin N) → M.carrier) :
    P.hochschildDiff el er (f.compLeft (Finset (Fin N)) g) =
      f.compLeft (Finset (Fin N)) (M.hochschildDiff el er g) :=
  funext fun J => BimoduleComplex.koszulDiff_comp _ _ f
    (fun i x => by simp only [LinearMap.sub_apply, map_sub, hf.xl, hf.xr]) g J

/-- A bimodule map takes cycles to cycles. -/
theorem IsBimodHom.compLeft_mem_hochschildCycles (hf : IsBimodHom M P s t f) {l p q b b' : ℤ}
    (hq : p + s = q) (hb : b + t = b') {g : Finset (Fin N) → M.carrier}
    (hg : g ∈ M.hochschildCycles el er l p b) :
    f.compLeft (Finset (Fin N)) g ∈ P.hochschildCycles el er l q b' := by
  refine Submodule.mem_inf.mpr ⟨hf.compLeft_mem_hochschildChains el hq hb hg.1, ?_⟩
  rw [LinearMap.mem_ker, hf.hochschildDiff_compLeft, LinearMap.mem_ker.mp hg.2, map_zero]

/-- A bimodule map takes boundaries to boundaries. -/
theorem IsBimodHom.compLeft_mem_hochschildBoundaries (hf : IsBimodHom M P s t f) {l p q b b' : ℤ}
    (hq : p + s = q) (hb : b + t = b') {g : Finset (Fin N) → M.carrier}
    (hg : g ∈ M.hochschildBoundaries el er l p b) :
    f.compLeft (Finset (Fin N)) g ∈ P.hochschildBoundaries el er l q b' := by
  obtain ⟨u, hu, rfl⟩ := hg
  exact ⟨_, hf.compLeft_mem_hochschildChains el hq hb hu, hf.hochschildDiff_compLeft el er u⟩

/-- The class of a Koszul cycle in the Hochschild homology of a term. -/
def termHomologyMk (M : GradedBimoduleComplex k wl wr) (l p b : ℤ) :
    ↥(M.hochschildCycles el er l p b) →ₗ[k] M.termHomology el er l p b :=
  Submodule.mkQ _

/-- The class in the homology of the termwise Hochschild homology. -/
def termwiseMk (M : GradedBimoduleComplex k wl wr) (l p b : ℤ) :
    ↥(LinearMap.ker (M.termHomologyMap el er l p b (b + 1) rfl)) →ₗ[k]
      M.termwiseHomology el er l p b :=
  Submodule.mkQ _

/-- Every class is that of a cycle. -/
theorem termwise_induction {l p b : ℤ} {motive : M.termwiseHomology el er l p b → Prop}
    (h : ∀ z hz, motive (termwiseMk el er M l p b ⟨termHomologyMk el er M l p b z, hz⟩))
    (x : M.termwiseHomology el er l p b) : motive x := by
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  exact h z hy

/-- The map that a bimodule map induces on the Hochschild homology of a term. -/
def termHomologyHom (hf : IsBimodHom M P s t f) {l p q b b' : ℤ} (hq : p + s = q)
    (hb : b + t = b') : M.termHomology el er l p b →ₗ[k] P.termHomology el er l q b' :=
  Submodule.mapQ _ _
    ((f.compLeft (Finset (Fin N))).restrict
      fun _ hg => hf.compLeft_mem_hochschildCycles el er hq hb hg)
    fun _ hg => hf.compLeft_mem_hochschildBoundaries el er hq hb hg

/-- A chain map commutes with the maps that the differentials induce. -/
theorem termHomologyHom_termHomologyMap (hf : IsBimodHom M P s 0 f)
    (hd : ∀ m, f (M.d m) = P.d (f m)) {l p q b b' : ℤ} (hq : p + s = q) (hb : b + 1 = b')
    (x : M.termHomology el er l p b) :
    termHomologyHom el er hf hq (add_zero b') (M.termHomologyMap el er l p b b' hb x) =
      P.termHomologyMap el er l q b b' hb (termHomologyHom el er hf hq (add_zero b) x) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (Submodule.Quotient.mk (p := (P.hochschildBoundaries el er l q b').submoduleOf
    (P.hochschildCycles el er l q b'))) (Subtype.ext (funext fun I => hd (z.1 I)))

/-- The map that a chain map induces on the homology of the termwise Hochschild homology. -/
def termwiseMap (hf : IsBimodHom M P s 0 f) (hd : ∀ m, f (M.d m) = P.d (f m)) {l p q : ℤ}
    (hq : p + s = q) (b : ℤ) :
    M.termwiseHomology el er l p b →ₗ[k] P.termwiseHomology el er l q b :=
  Submodule.mapQ _ _
    ((termHomologyHom el er hf hq (add_zero b)).restrict fun x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← termHomologyHom_termHomologyMap el er hf hd hq rfl x, hx, map_zero])
    fun x hx => by
      obtain ⟨y, hy⟩ := hx
      refine ⟨termHomologyHom el er hf hq (add_zero (b - 1)) y, ?_⟩
      rw [← termHomologyHom_termHomologyMap el er hf hd hq (sub_add_cancel b 1) y, hy]
      rfl

/-- The map on the class of a cycle. -/
theorem termwiseMap_mk (hf : IsBimodHom M P s 0 f) (hd : ∀ m, f (M.d m) = P.d (f m)) {l p q : ℤ}
    (hq : p + s = q) (b : ℤ) (z : ↥(M.hochschildCycles el er l p b))
    (hz : termHomologyMk el er M l p b z ∈
      LinearMap.ker (M.termHomologyMap el er l p b (b + 1) rfl)) :
    ∃ h, termwiseMap el er hf hd hq b (termwiseMk el er M l p b ⟨_, hz⟩) =
      termwiseMk el er P l q b ⟨termHomologyMk el er P l q b
        ⟨f.compLeft (Finset (Fin N)) z.1,
          hf.compLeft_mem_hochschildCycles el er hq (add_zero b) z.2⟩, h⟩ :=
  ⟨_, rfl⟩

/-- The identity induces the identity. -/
theorem termwiseMap_id {f : M.carrier →ₗ[k] M.carrier} (hf : IsBimodHom M M s 0 f)
    (hd : ∀ m, f (M.d m) = M.d (f m)) (hid : ∀ m, f m = m) {l p : ℤ} (hq : p + s = p) (b : ℤ)
    (x : M.termwiseHomology el er l p b) : termwiseMap el er hf hd hq b x = x := by
  induction x using termwise_induction with
  | h z hz =>
    obtain ⟨_, e⟩ := termwiseMap_mk el er hf hd hq b z hz
    rw [e]
    refine congrArg (termwiseMk el er M l p b) (Subtype.ext ?_)
    refine congrArg (termHomologyMk el er M l p b) (Subtype.ext (funext fun I => ?_))
    exact hid (z.1 I)

/-- Composites induce composites. -/
theorem termwiseMap_termwiseMap {s' s'' : ℤ} {g : P.carrier →ₗ[k] Q.carrier}
    {e : M.carrier →ₗ[k] Q.carrier} (hf : IsBimodHom M P s 0 f)
    (hd : ∀ m, f (M.d m) = P.d (f m)) (hg : IsBimodHom P Q s' 0 g)
    (hd' : ∀ m, g (P.d m) = Q.d (g m)) (he : IsBimodHom M Q s'' 0 e)
    (hd'' : ∀ m, e (M.d m) = Q.d (e m)) (hgf : ∀ m, e m = g (f m)) {l p q r : ℤ}
    (hq : p + s = q) (hr : q + s' = r) (hr' : p + s'' = r) (b : ℤ)
    (x : M.termwiseHomology el er l p b) :
    termwiseMap el er hg hd' hr b (termwiseMap el er hf hd hq b x) =
      termwiseMap el er he hd'' hr' b x := by
  induction x using termwise_induction with
  | h z hz =>
    obtain ⟨h₁, e₁⟩ := termwiseMap_mk el er hf hd hq b z hz
    obtain ⟨_, e₂⟩ := termwiseMap_mk el er hg hd' hr b _ h₁
    obtain ⟨_, e₃⟩ := termwiseMap_mk el er he hd'' hr' b z hz
    rw [e₁, e₂, e₃]
    refine congrArg (termwiseMk el er Q l r b) (Subtype.ext ?_)
    refine congrArg (termHomologyMk el er Q l r b) (Subtype.ext (funext fun I => ?_))
    exact (hgf (z.1 I)).symm

/-- A map that is the sum of others induces the sum. -/
theorem termwiseMap_eq_sum {E : Type} [Fintype E] {g : E → M.carrier →ₗ[k] P.carrier}
    (hf : IsBimodHom M P s 0 f) (hd : ∀ m, f (M.d m) = P.d (f m))
    (hg : ∀ i, IsBimodHom M P s 0 (g i)) (hd' : ∀ i m, g i (M.d m) = P.d (g i m))
    (hsum : ∀ m, f m = ∑ i, g i m) {l p q : ℤ} (hq : p + s = q) (b : ℤ)
    (x : M.termwiseHomology el er l p b) :
    termwiseMap el er hf hd hq b x = ∑ i, termwiseMap el er (hg i) (hd' i) hq b x := by
  induction x using termwise_induction with
  | h z hz =>
    choose hi ei using fun i => termwiseMap_mk el er (hg i) (hd' i) hq b z hz
    obtain ⟨_, e⟩ := termwiseMap_mk el er hf hd hq b z hz
    rw [e, Finset.sum_congr rfl fun i _ => ei i, ← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [Submodule.coe_sum, ← map_sum]
    refine congrArg _ (Subtype.ext (funext fun I => ?_))
    simp [hsum]

/-- **Homotopic chain maps induce the same map.** -/
theorem termwiseMap_eq_of_homotopy {g h : M.carrier →ₗ[k] P.carrier} (hf : IsBimodHom M P s 0 f)
    (hd : ∀ m, f (M.d m) = P.d (f m)) (hg : IsBimodHom M P s 0 g)
    (hd' : ∀ m, g (M.d m) = P.d (g m)) (hh : IsBimodHom M P s (-1) h)
    (hfg : ∀ m, f m - g m = P.d (h m) + h (M.d m)) {l p q : ℤ} (hq : p + s = q) (b : ℤ)
    (x : M.termwiseHomology el er l p b) :
    termwiseMap el er hf hd hq b x = termwiseMap el er hg hd' hq b x := by
  induction x using termwise_induction with
  | h z hz =>
    obtain ⟨_, e₁⟩ := termwiseMap_mk el er hf hd hq b z hz
    obtain ⟨_, e₂⟩ := termwiseMap_mk el er hg hd' hq b z hz
    rw [e₁, e₂]
    refine (Submodule.Quotient.eq _).2 ?_
    refine ⟨termHomologyMk el er P l q (b - 1) ⟨h.compLeft (Finset (Fin N)) z.1,
      hh.compLeft_mem_hochschildCycles el er hq (sub_eq_add_neg b 1).symm z.2⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ?_
    have hdz : M.d.compLeft (Finset (Fin N)) z.1 ∈ M.hochschildBoundaries el er l p (b + 1) := by
      have hz' := LinearMap.mem_ker.1 hz
      change Submodule.Quotient.mk (p := (M.hochschildBoundaries el er l p (b + 1)).submoduleOf
        (M.hochschildCycles el er l p (b + 1)))
        ⟨_, M.compLeft_d_mem_hochschildCycles el er rfl z.1 z.2⟩ = 0 at hz'
      exact Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero
        ((M.hochschildBoundaries el er l p (b + 1)).submoduleOf
          (M.hochschildCycles el er l p (b + 1)))).1 hz')
    have hhd := neg_mem (hh.compLeft_mem_hochschildBoundaries el er hq
      (show b + 1 + (-1) = b by ring) hdz)
    rw [Submodule.submoduleOf, Submodule.mem_comap]
    convert hhd using 1
    funext I
    simp [hfg]

/-- **Homotopy equivalent complexes have the same termwise homology.** -/
theorem HtpyEquiv.nonempty_termwiseHomology_equiv (h : HtpyEquiv M P) (l p b : ℤ) :
    Nonempty (M.termwiseHomology el er l p b ≃ₗ[k] P.termwiseHomology el er l p b) := by
  obtain ⟨e⟩ := h
  have hp : p + 0 = p := add_zero p
  refine ⟨LinearEquiv.ofLinearMap (termwiseMap el er e.hf e.f_d hp b)
    (termwiseMap el er e.hg e.g_d hp b) (LinearMap.ext fun x => ?_)
    (LinearMap.ext fun x => ?_)⟩
  · have hc := (e.hf.comp e.hg).congr_deg (add_zero 0) (add_zero 0)
    have hcd : ∀ m, (e.f ∘ₗ e.g) (P.d m) = P.d ((e.f ∘ₗ e.g) m) := fun m => by
      simp [e.f_d, e.g_d]
    show termwiseMap el er e.hf e.f_d hp b (termwiseMap el er e.hg e.g_d hp b x) = x
    rw [termwiseMap_termwiseMap el er e.hg e.g_d e.hf e.f_d hc hcd (fun _ => rfl) hp hp hp,
      termwiseMap_eq_of_homotopy el er hc hcd (IsBimodHom.id P) (fun _ => rfl) e.hh' e.fg hp b x,
      termwiseMap_id el er (IsBimodHom.id P) (fun _ => rfl) (fun _ => rfl) hp b x]
  · have hc := (e.hg.comp e.hf).congr_deg (add_zero 0) (add_zero 0)
    have hcd : ∀ m, (e.g ∘ₗ e.f) (M.d m) = M.d ((e.g ∘ₗ e.f) m) := fun m => by
      simp [e.f_d, e.g_d]
    show termwiseMap el er e.hg e.g_d hp b (termwiseMap el er e.hf e.f_d hp b x) = x
    rw [termwiseMap_termwiseMap el er e.hf e.f_d e.hg e.g_d hc hcd (fun _ => rfl) hp hp hp,
      termwiseMap_eq_of_homotopy el er hc hcd (IsBimodHom.id M) (fun _ => rfl) e.hh e.gf hp b x,
      termwiseMap_id el er (IsBimodHom.id M) (fun _ => rfl) (fun _ => rfl) hp b x]

set_option maxSynthPendingDepth 3 in
/-- **A complex split into shifted copies of another has the product of its homologies.** -/
theorem nonempty_termwiseHomology_equiv_pi {E : Type} [Fintype E] [DecidableEq E] (deg : E → ℤ)
    (inj : E → M.carrier →ₗ[k] P.carrier) (prj : E → P.carrier →ₗ[k] M.carrier)
    (hi : ∀ e, IsBimodHom M P (deg e) 0 (inj e)) (hid : ∀ e m, inj e (M.d m) = P.d (inj e m))
    (hp : ∀ e, IsBimodHom P M (-deg e) 0 (prj e)) (hpd : ∀ e m, prj e (P.d m) = M.d (prj e m))
    (hpi : ∀ e e' m, prj e' (inj e m) = if e = e' then m else 0)
    (hip : ∀ m, ∑ e, inj e (prj e m) = m) (l p b : ℤ) :
    Nonempty (P.termwiseHomology el er l p b ≃ₗ[k]
      ((e : E) → M.termwiseHomology el er l (p - deg e) b)) := by
  have hq : ∀ e, p + -deg e = p - deg e := fun e => (sub_eq_add_neg p (deg e)).symm
  have hq' : ∀ e, p - deg e + deg e = p := fun e => sub_add_cancel p (deg e)
  refine ⟨LinearEquiv.ofLinearMap
    (LinearMap.pi fun e => termwiseMap el er (hp e) (hpd e) (hq e) b)
    (∑ e, termwiseMap el er (hi e) (hid e) (hq' e) b ∘ₗ LinearMap.proj e)
    (LinearMap.ext fun x => funext fun e' => ?_) (LinearMap.ext fun x => ?_)⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, map_sum, LinearMap.id_apply]
    rw [Finset.sum_eq_single e' _ (fun h => absurd (Finset.mem_univ e') h)]
    · rw [termwiseMap_termwiseMap el er (hi e') (hid e') (hp e') (hpd e')
        (IsBimodHom.id M) (fun _ => rfl) (fun m => by simp [hpi]) (hq' e') (hq e') (add_zero _),
        termwiseMap_id el er (IsBimodHom.id M) (fun _ => rfl) (fun _ => rfl) (add_zero _)]
    · intro e _ hne
      have hz := (IsBimodHom.zero M M (deg e - deg e') 0)
      rw [termwiseMap_termwiseMap el er (hi e) (hid e) (hp e') (hpd e')
        hz (fun _ => by simp) (fun m => by simp [hpi, hne]) (hq' e) (hq e') (by ring),
        termwiseMap_eq_sum el er (E := Empty) (g := fun i => i.elim) hz (fun _ => by simp)
          (fun i => i.elim) (fun i => i.elim) (fun m => by simp) _ b]
      simp
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      LinearMap.pi_apply, LinearMap.id_apply]
    have hc := fun e => ((hi e).comp (hp e)).congr_deg (neg_add_cancel (deg e)) (add_zero 0)
    have hcd : ∀ e m, (inj e ∘ₗ prj e) (P.d m) = P.d ((inj e ∘ₗ prj e) m) := fun e m => by
      simp [hpd, hid]
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
      ((termwiseMap_eq_sum el er (IsBimodHom.id P) (fun _ => rfl) hc hcd
        (fun m => (hip m).symm) (add_zero p) b x).symm.trans
        (termwiseMap_id el er (IsBimodHom.id P) (fun _ => rfl) (fun _ => rfl) (add_zero p) b x))
    exact termwiseMap_termwiseMap el er (hp e) (hpd e) (hi e) (hid e) (hc e) (hcd e)
      (fun _ => rfl) (hq e) (hq' e) (add_zero p) b x

end GradedBimoduleComplex

end Soergel
