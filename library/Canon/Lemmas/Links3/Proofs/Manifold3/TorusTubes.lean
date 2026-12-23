import Canon.Lemmas.Links3.Manifold3.SolidToriLink
import Canon.Lemmas.Links3.Proofs.Manifold3.TorusEndedManifold
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Drilling
import Canon.Published3.Manifold3.FramedLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Solid tori in a manifold with torus ends

Disjoint open solid tori, as in `SeibergWitten.TorsionSide.TorusTubes`, avoid the parametrised ends
of the manifold.  They are the official framed links with this property.  In a manifold with an end
there are also framed links without it, with any positive number of components.

## Main definitions

* `Published3.Links.TorusTubes.AvoidsEnds`: the solid tori of a framed link avoid the ends.
* `Published3.Links.TorusTubes.framedLinkEquiv`: disjoint open solid tori away from the ends are the
  framed links that avoid the ends.

## Main results

* `Published3.Links.TorusTubes.exists_not_avoidsEnds`: the other framed links exist in every
  manifold with an end.
-/

noncomputable section

namespace Published3.Links.TorusTubes

open SeibergWitten.TorsionSide Set
open scoped Manifold ContDiff Real

/-- The open solid tori `S¹ × ℂ` of the framed link `F` avoid the ends of the manifold, which are
parametrised by all of `T² × ℝ`.  The complement of the link then has disjoint ends again.  A
manifold in which the ends are dense has no such framed link but the empty one. -/
def AvoidsEnds {ι : Type*} {M : TorusEndedManifold ι} {n : ℕ} (F : M.FramedLink n) : Prop :=
  ∀ i p j q, F.tube i p ≠ M.torusEnd j q

/-- Two families of solid tori with the same parametrisations are equal. -/
theorem torusTubes_ext {M : TorusManifold} {n : ℕ} {T T' : TorusTubes M n}
    (h : ∀ i p, T.tube i p = T'.tube i p) : T = T' := by
  cases T
  cases T'
  congr
  exact funext fun i => ContinuousMap.ext (h i)

/-- Two framed links with the same solid tori are equal. -/
theorem framedLink_ext {ι : Type*} {M : TorusEndedManifold ι} {n : ℕ} {F G : M.FramedLink n}
    (h : ∀ i p, F.tube i p = G.tube i p) : F = G := by
  obtain ⟨L, T⟩ := F
  obtain ⟨L', T'⟩ := G
  obtain rfl : L = L' := Knot.Link.ext fun i t => by
    rw [← T.core, ← T'.core]
    exact h i _
  obtain rfl : T = T' := by
    cases T
    cases T'
    congr
    exact funext fun i => funext (h i)
  rfl

/-- **Disjoint open solid tori** in a manifold with torus ends, away from the ends, are the same as
the framed links in the official sense whose solid tori avoid the ends. -/
def framedLinkEquiv (M : TorusManifold) (n : ℕ) :
    TorusTubes M n ≃ {F : (TorusEnds.equiv M).2.FramedLink n // AvoidsEnds F} where
  toFun T :=
    have hinj : ∀ i j p q, T.tube i p = T.tube j q → i = j ∧ p = q := fun i j p q h => by
      by_cases hij : i = j
      · subst hij
        exact ⟨rfl, (T.isOpenEmbedding_tube i).injective h⟩
      · exact absurd ⟨q, h.symm⟩ (disjoint_left.1 (T.disjoint_tube hij) ⟨p, rfl⟩)
    ⟨{ link := Knot.Link.ofSolidTori T.isLocalDiffeomorph_tube hinj
       tube := Knot.Tube.ofSolidTori T.isLocalDiffeomorph_tube hinj },
      fun i _ j q h => disjoint_left.1 (T.disjoint_tube_torusEnd i j) ⟨_, rfl⟩ ⟨q, h.symm⟩⟩
  invFun F :=
    have hF (i : Fin n) : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
        fun p : Circle × ℂ => F.1.tube i (Complex.arg p.1, p.2) :=
      F.1.tube.isLocalDiffeomorph_of_apply_exp (F.1.tube.apply_arg_exp i)
    have hinj {i j : Fin n} {p q : Circle × ℂ}
        (h : F.1.tube i (Complex.arg p.1, p.2) = F.1.tube j (Complex.arg q.1, q.2)) :
        i = j ∧ p = q := by
      obtain ⟨hij, hw, k, hk⟩ := F.1.tube.injective h
      refine ⟨hij, Prod.ext ?_ hw⟩
      rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
      exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    { tube := fun i => ⟨_, (hF i).contMDiff.continuous⟩
      isOpenEmbedding_tube := fun i =>
        (hF i).isLocalHomeomorph.isOpenEmbedding_of_injective fun p q h => (hinj h).2
      isLocalDiffeomorph_tube := hF
      disjoint_tube := fun i j hij => disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ =>
        hij (hinj (hp.trans hq.symm)).1
      disjoint_tube_torusEnd := fun i j => disjoint_left.2 fun x ⟨p, hp⟩ ⟨q, hq⟩ =>
        F.2 i _ j q (hp.trans hq.symm) }
  left_inv T := torusTubes_ext fun i p =>
    congrArg (fun z => T.tube i (z, p.2)) (Circle.exp_arg p.1)
  right_inv F := Subtype.ext (framedLink_ext fun i p => F.1.tube.apply_arg_exp i p.1 p.2)

/-! ### Framed links in the ends -/

/-- The plane as a disc in an annulus, at a distance less than two from the height `c`. -/
def annulusDisc (c : ℝ) (w : ℂ) : Circle × ℝ :=
  (Circle.exp (Real.arctan w.re), c + Real.arctan w.im)

/-- The discs at the heights `4 i` are disjoint and embedded. -/
theorem annulusDisc_injective {i j : ℕ} {v w : ℂ}
    (h : annulusDisc (4 * i) v = annulusDisc (4 * j) w) : i = j ∧ v = w := by
  have hpi := Real.pi_lt_four
  have h1 := Real.neg_pi_div_two_lt_arctan
  have h2 := Real.arctan_lt_pi_div_two
  have h3 : Circle.exp (Real.arctan v.re) = Circle.exp (Real.arctan w.re) := congrArg Prod.fst h
  have h4 : 4 * (i : ℝ) + Real.arctan v.im = 4 * j + Real.arctan w.im := congrArg Prod.snd h
  have hij : i = j := by
    have h5 : (i : ℝ) < j + 1 := by linarith [h1 v.im, h2 w.im]
    have h6 : (j : ℝ) < i + 1 := by linarith [h1 w.im, h2 v.im]
    have h7 : i < j + 1 := by exact_mod_cast h5
    have h8 : j < i + 1 := by exact_mod_cast h6
    omega
  subst hij
  have h5 (x : ℝ) : Real.arctan x ∈ Ioc (-π) π :=
    ⟨by linarith [h1 x, Real.pi_pos], by linarith [h2 x, Real.pi_pos]⟩
  exact ⟨rfl, Complex.ext
    (Real.arctan_injective (Circle.invOn_arg_exp.1.injOn (h5 v.re) (h5 w.re) h3))
    (Real.arctan_injective (add_left_cancel h4))⟩

theorem isLocalDiffeomorph_annulusDisc (c : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (annulusDisc c) := by
  intro w
  have hre : HasFDerivAt (fun w : ℂ => Real.arctan w.re) ((1 / (1 + w.re ^ 2)) • Complex.reCLM) w :=
    (Real.hasDerivAt_arctan w.re).comp_hasFDerivAt w Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => c + Real.arctan w.im)
      ((1 / (1 + w.im ^ 2)) • Complex.imCLM) w :=
    ((Real.hasDerivAt_arctan w.im).const_add c).comp_hasFDerivAt w Complex.imCLM.hasFDerivAt
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun w : ℂ => (Real.arctan w.re, c + Real.arctan w.im)) w := by
    have h2 : 1 + w.re ^ 2 ≠ 0 := by positivity
    have h3 : 1 + w.im ^ 2 ≠ 0 := by positivity
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Filter.Eventually.of_forall fun v => ((Real.contDiff_arctan.comp
        Complex.reCLM.contDiff).prodMk (contDiff_const.add
          (Real.contDiff_arctan.comp Complex.imCLM.contDiff))).contDiffAt) (hre.prodMk him)
      ⟨fun a b hab => Complex.ext (mul_left_cancel₀ (one_div_ne_zero h2) (congrArg Prod.fst hab))
        (mul_left_cancel₀ (one_div_ne_zero h3) (congrArg Prod.snd hab)),
      fun b => ⟨⟨(1 + w.re ^ 2) * b.1, (1 + w.im ^ 2) * b.2⟩, Prod.ext ?_ ?_⟩⟩
    · exact (mul_assoc _ _ _).symm.trans (by rw [one_div_mul_cancel h2, one_mul])
    · exact (mul_assoc _ _ _).symm.trans (by rw [one_div_mul_cancel h3, one_mul])
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map Circle.exp (id : ℝ → ℝ)) := by
    rw [modelWithCornersSelf_prod]
    erw [← chartedSpaceSelf_prod]
    exact Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
  exact IsLocalDiffeomorphAt.comp _ _ h1 (h2 _)

/-- **Framed links in an end**: a manifold with an end contains framed links with any positive
number of components whose solid tori do not avoid the ends. -/
theorem exists_not_avoidsEnds {ι : Type*} (M : TorusEndedManifold ι) (j : ι) {n : ℕ} (hn : 0 < n) :
    ∃ F : M.FramedLink n, ¬AvoidsEnds F := by
  let f (i : Fin n) (p : Circle × ℂ) : M.carrier :=
    M.torusEnd j ((p.1, (annulusDisc (4 * (i : ℕ)) p.2).1), (annulusDisc (4 * (i : ℕ)) p.2).2)
  let e : (Circle × (Circle × ℝ)) ≃ₘ^∞⟮(𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ)),
      ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)⟯ ((Circle × Circle) × ℝ) :=
    { toEquiv := (Equiv.prodAssoc Circle Circle ℝ).symm
      contMDiff_toFun := (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
        (contMDiff_snd.comp contMDiff_snd)
      contMDiff_invFun := (contMDiff_fst.comp contMDiff_fst).prodMk
        ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) }
  have hf (i : Fin n) : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f i) :=
    (M.isLocalDiffeomorph_torusEnd j).comp' <| e.isLocalDiffeomorph.comp' <|
      (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph.prodMap
        (isLocalDiffeomorph_annulusDisc _)
  have hinj (i k : Fin n) (p q : Circle × ℂ) (h : f i p = f k q) : i = k ∧ p = q := by
    have h1 := (M.injective_torusEnd j j _ _ h).2
    have h2 : annulusDisc (4 * (i : ℕ)) p.2 = annulusDisc (4 * (k : ℕ)) q.2 :=
      congrArg (fun x => (x.1.2, x.2)) h1
    exact ⟨Fin.ext (annulusDisc_injective h2).1,
      Prod.ext (congrArg (fun x => x.1.1) h1) (annulusDisc_injective h2).2⟩
  exact ⟨⟨_, Knot.Tube.ofSolidTori hf hinj⟩, fun h => h ⟨0, hn⟩ (0, 0) j _ rfl⟩

end Published3.Links.TorusTubes
