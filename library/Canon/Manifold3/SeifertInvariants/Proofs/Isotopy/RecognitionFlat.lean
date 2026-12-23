/-
Excluded symbols with Euler number zero: the half-turn and the Hantzsche–Wendt manifold.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.GlobalSection
import Canon.Lemmas.Manifold3.SeifertIsotopy.FlatModels
import Canon.Lemmas.Manifold3.SeifertIsotopy.Turn
import Canon.Lemmas.Surface.TorusInvolution
import Canon.Manifold3.HalfTurnManifold
import Canon.Manifold3.HantzscheWendt
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Cases

/-!
# Recognition of the flat symbols other than that of the torus

With Euler number zero, the sphere with four pairs of multiplicity two and the Klein bottle without
pairs are symbols of the half-turn manifold, and the projective plane with two pairs of
multiplicity two is that of the Hantzsche–Wendt manifold.  The reflection of the base makes the
symbol of each model fibration the same for both orientations, which fixes `b`.

## Main results

* `Manifold3.SeifertFibration.HasInvariants.isHalfTurnManifold_of_sphere`
* `Manifold3.SeifertFibration.HasInvariants.isHalfTurnManifold_of_klein`
* `Manifold3.SeifertFibration.HasInvariants.isHantzscheWendt`
-/

open Set Topology Real
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open Manifold in
/-- The quotient of the 3-torus by the half turn is the mapping torus of the inversion of the
torus. -/
theorem isHalfTurnManifold_halfTurn : IsHalfTurnManifold HalfTurn := by
  have h := isAxisCovering_halfTurn_axis
  let P : ℂ × ℝ → HalfTurn := fun x => HalfTurn.proj (axisCoordHomeomorph 1 x)
  have hper : ∀ (a a' : ℂ) (t : ℝ), planeToTorus a' = planeToTorus a → P (a', t) = P (a, t) :=
    fun a a' t he => by
      simpa [P] using h.periodic a (a' - a) t (planeToTorus_eq_iff.1 he) 0
  choose g hg using planeToTorus_surjective
  let f : (Circle × Circle) × unitInterval → HalfTurn := fun x => P (g x.1, (x.2 : ℝ) / 2)
  have hf : ∀ a (s : unitInterval), f (planeToTorus a, s) = P (a, (s : ℝ) / 2) := fun a s =>
    hper _ _ _ (hg _)
  have hq : IsQuotientMap (Prod.map planeToTorus (id : unitInterval → unitInterval)) := by
    have hexp : IsOpenMap fun x : ℝ => Circle.exp (2 * π * x) :=
      isLocalHomeomorph_circleExp.isOpenMap.comp
        (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').isOpenMap
    have hopen : IsOpenMap planeToTorus :=
      (hexp.prodMap hexp).comp Complex.equivRealProdCLM.toHomeomorph.isOpenMap
    refine (hopen.prodMap IsOpenMap.id).isQuotientMap ?_
      (planeToTorus_surjective.prodMap Function.surjective_id)
    unfold planeToTorus
    fun_prop
  have hfc : Continuous f := hq.continuous_iff.2 <| by
    refine Continuous.congr ?_ fun x => (hf x.1 x.2).symm
    exact h.isLocalHomeomorph.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).div_const 2))
  have hrel : ∀ x y, Homeomorph.MappingTorus.Rel (Homeomorph.inv (Circle × Circle)) x y →
      f x = f y := by
    rintro ⟨u, s⟩ ⟨v, s'⟩ ⟨rfl, rfl, rfl⟩
    obtain ⟨a, rfl⟩ := planeToTorus_surjective u
    show f (planeToTorus a, 0) = f ((planeToTorus a)⁻¹, 1)
    rw [← planeToTorus_neg, hf, hf]
    refine (h.eq_iff _ _ _ _).2 ⟨1, ?_, 0, by norm_num⟩
    simpa using isGrid_zero
  let F : Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)) → HalfTurn :=
    Quot.lift f hrel
  have hFc : Continuous F := continuous_quot_lift hrel hfc
  have hFs : Function.Surjective F := fun x => by
    obtain ⟨⟨a, t⟩, rfl⟩ := h.surjective x
    -- move the height into `[0, 1/2]` by an integer and at most one screw
    rcases le_or_gt (Int.fract t) (1 / 2) with hle | hgt
    · refine ⟨Quot.mk _ (planeToTorus a, ⟨2 * Int.fract t, by
        constructor <;> linarith [Int.fract_nonneg t]⟩), (hf a _).trans ?_⟩
      refine (h.eq_iff _ _ _ _).2 ⟨0, by simpa using isGrid_zero, ⌊t⌋, ?_⟩
      show t = _
      simp only [Matrix.cons_val_zero, one_mul, add_zero]
      linarith [Int.fract_add_floor t]
    · refine ⟨Quot.mk _ (planeToTorus (-a), ⟨2 * Int.fract t - 1, by
        constructor <;> linarith [Int.fract_lt_one t]⟩), (hf (-a) _).trans ?_⟩
      refine (h.eq_iff _ _ _ _).2 ⟨1, by simpa using isGrid_zero, ⌊t⌋, ?_⟩
      show t = _
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
      linarith [Int.fract_add_floor t]
  have hFi : Function.Injective F := by
    rintro ⟨u, s⟩ ⟨v, s'⟩ he
    obtain ⟨a, rfl⟩ := planeToTorus_surjective u
    obtain ⟨b, rfl⟩ := planeToTorus_surjective v
    replace he : P (a, (s : ℝ) / 2) = P (b, (s' : ℝ) / 2) := (hf a s).symm.trans (he.trans (hf b s'))
    obtain ⟨i, hi, n, hn⟩ := (h.eq_iff _ _ _ _).1 he
    have hs := s.2
    have hs' := s'.2
    simp only [mem_Icc] at hs hs'
    fin_cases i
    · have hn0 : n = 0 := by
        simp only [Fin.zero_eta, Matrix.cons_val_zero, one_mul, add_zero] at hn
        have h1 : (n : ℝ) < 1 := by linarith
        have h2 : (-1 : ℝ) < n := by linarith
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      subst hn0
      have hss : s' = s := Subtype.ext (by simp at hn; linarith)
      subst hss
      have hab : planeToTorus b = planeToTorus a :=
        planeToTorus_eq_iff.2 (by simpa using hi)
      rw [hab]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hn
      have hab : planeToTorus b = (planeToTorus a)⁻¹ := by
        rw [← planeToTorus_neg, planeToTorus_eq_iff]
        simpa using hi
      have hn' : n = 0 ∨ n = -1 := by
        have h1 : (n : ℝ) < 1 := by linarith
        have h2 : (-2 : ℝ) < n := by linarith
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -2 < n := by exact_mod_cast h2
        omega
      rcases hn' with rfl | rfl
      · obtain ⟨rfl, rfl⟩ : s = 0 ∧ s' = 1 :=
          ⟨Subtype.ext (show (s : ℝ) = 0 by push_cast at hn; linarith),
            Subtype.ext (show (s' : ℝ) = 1 by push_cast at hn; linarith)⟩
        exact Quot.sound ⟨rfl, rfl, hab⟩
      · obtain ⟨rfl, rfl⟩ : s = 1 ∧ s' = 0 :=
          ⟨Subtype.ext (show (s : ℝ) = 1 by push_cast at hn; linarith),
            Subtype.ext (show (s' : ℝ) = 0 by push_cast at hn; linarith)⟩
        refine (Quot.sound ⟨rfl, rfl, ?_⟩).symm
        show planeToTorus a = (planeToTorus b)⁻¹
        rw [hab, inv_inv]
  exact ⟨(Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hFi, hFs⟩) hFc).symm⟩

open Manifold in
/-- The quotient of the 3-torus by the screws is the Hantzsche–Wendt manifold. -/
theorem isHantzscheWendt_quotient : IsHantzscheWendt HantzscheWendt := by
  refine ⟨fun x => HantzscheWendt.proj (WithLp.toLp 2 x),
    (HantzscheWendt.isLocalHomeomorph_proj.isOpenMap.isQuotientMap
      HantzscheWendt.isLocalHomeomorph_proj.continuous HantzscheWendt.proj_surjective).comp
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.isQuotientMap, fun x y => ?_⟩
  simp only [HantzscheWendt.proj_eq_proj_iff_exists, hantzscheWendtRel, Fin.forall_fin_succ,
    funext_iff, exists_or, IsEmpty.forall_iff, and_true]
  simp
  constructor
  · rintro (⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ |
      ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩)
    · exact Or.inl ⟨![a, b, c], by simp; linarith, by simp; linarith, by simp; linarith⟩
    · exact Or.inr (Or.inl ⟨![a, b, c], by simp; linarith, by simp; linarith, by simp; linarith⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨![a, b, c], by simp; linarith, by simp; linarith, by simp; linarith⟩))
    · exact Or.inr (Or.inr (Or.inr
        ⟨![a, b, c], by simp; linarith, by simp; linarith, by simp; linarith⟩))
  · rintro (⟨n, h0, h1, h2⟩ | ⟨n, h0, h1, h2⟩ | ⟨n, h0, h1, h2⟩ | ⟨n, h0, h1, h2⟩)
    · exact Or.inl ⟨⟨n 0, by linarith⟩, ⟨n 1, by linarith⟩, ⟨n 2, by linarith⟩⟩
    · exact Or.inr (Or.inl ⟨⟨n 0, by linarith⟩, ⟨n 1, by linarith⟩, ⟨n 2, by linarith⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨⟨n 0, by linarith⟩, ⟨n 1, by linarith⟩, ⟨n 2, by linarith⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨n 0, by linarith⟩, ⟨n 1, by linarith⟩, ⟨n 2, by linarith⟩⟩))

namespace SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}

/-- A symbol with Euler number zero and multiplicities two is that of every fibration over a base
of the same type with as many exceptional fibres, all of multiplicity two, and one symbol for both
orientations. -/
theorem HasInvariants.nonempty_homeomorph_of_symmetric [ConnectedSpace M] {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
    [T2Space M'] [CompactSpace M'] [ConnectedSpace M'] (h : S.HasInvariants o I)
    (hI : I.IsNormalised) (he : I.eulerSum = 0) (h2 : ∀ x ∈ I.pairs, x.1 = 2)
    (o' : Manifold.Orientation (𝓡 3) M') (S' : SeifertFibration M')
    (hB : if I.orientableBase then Surface.IsOfType (Quotient S'.fibres) I.genus 0 0
      else Surface.IsNonorientableOfGenus (Quotient S'.fibres) I.genus)
    (hcard : S'.regularPartᶜ.ncard = Multiset.card I.pairs)
    (hexc : ∀ b ∉ S'.regularPart, ∃ (p : ℤ) (φ : ℂ × Circle → M') (j : ℂ → Quotient S'.fibres),
      S'.IsTubeChart p 2 φ j ∧ j 0 = b)
    (hsymm : ∀ J : SeifertSymbol, S'.HasInvariants o' J → S'.HasInvariants (-o') J) :
    Nonempty (M ≃ₜ M') := by
  obtain ⟨J, ⟨hJ, hJS⟩, -⟩ := S'.existsUnique_normalised o'
  have hJp : J.pairs = Multiset.replicate (Multiset.card I.pairs) (2, 1) :=
    hcard ▸ hJS.pairs_eq_replicate hJ hexc
  have hIp : I.pairs = Multiset.replicate (Multiset.card I.pairs) (2, 1) :=
    Multiset.eq_replicate.2 ⟨rfl, fun x hx => by
      obtain ⟨h1, h3, -⟩ := hI x hx
      have hx2 := h2 x hx
      rw [hx2] at h3
      exact Prod.ext hx2 (show x.2 = 1 by omega)⟩
  have hJb := hJS.two_mul_b_eq_of_neg (hsymm J hJS) hJ fun x hx => by
    rw [hJp] at hx
    rw [Multiset.eq_of_mem_replicate hx]
  have hIb : 2 * I.b = -(Multiset.card I.pairs : ℤ) := by
    rw [SeifertSymbol.eulerSum, hIp, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul] at he
    push_cast at he
    exact_mod_cast (show (2 * I.b : ℚ) = -(Multiset.card I.pairs : ℚ) by linarith)
  rw [hJp, Multiset.card_replicate] at hJb
  obtain ⟨ho, hg⟩ := Surface.closedType_unique hJS.1 hB
  have hIJ : I = J := SeifertSymbol.ext (by omega) ho.symm hg.symm (hIp.trans hJp.symm)
  rw [← hIJ] at hJS
  obtain ⟨k, -, -⟩ := h.exists_homeomorph hJS
  exact ⟨k⟩

open Manifold in
/-- **The symbol over the sphere with four pairs of multiplicity two.** -/
theorem HasInvariants.isHalfTurnManifold_of_sphere [ConnectedSpace M] (h : S.HasInvariants o I)
    (hI : I.IsNormalised) (ho : I.orientableBase = true) (hg : I.genus = 0)
    (hc : Multiset.card I.pairs = 4) (h2 : ∀ x ∈ I.pairs, x.1 = 2) (he : I.eulerSum = 0) :
    IsHalfTurnManifold M := by
  obtain ⟨S', ⟨q, hq, hker⟩, hcard, hexc, hsymm⟩ := exists_halfTurn_sphereFibration
  have : ConnectedSpace HalfTurn :=
    HalfTurn.proj_surjective.connectedSpace HalfTurn.isLocalHomeomorph_proj.continuous
  have := S'.t2Space_fibreSpace
  obtain ⟨k⟩ := h.nonempty_homeomorph_of_symmetric hI he h2 HalfTurn.orientation S'
    (by rw [ho, if_pos rfl, hg]; exact Surface.isOfType_sphere_of_inversion hq hker)
    (hcard.trans hc.symm) hexc (hsymm _)
  exact isHalfTurnManifold_halfTurn.map fun e => k.trans e

open Manifold in
/-- **The symbol over the Klein bottle without pairs.** -/
theorem HasInvariants.isHalfTurnManifold_of_klein (h : S.HasInvariants o I)
    (ho : I.orientableBase = false) (hg : I.genus = 2) (hc : Multiset.card I.pairs = 0)
    (he : I.eulerSum = 0) : IsHalfTurnManifold M := by
  obtain ⟨S', hB', s, hs⟩ := exists_halfTurn_kleinFibration
  have hp : I.pairs = 0 := Multiset.card_eq_zero.1 hc
  have hb : I.b = 0 := by simpa [SeifertSymbol.eulerSum, hp] using he
  have hB : Surface.IsNonorientableOfGenus (Quotient S.fibres) 2 := by simpa [ho, hg] using h.1
  obtain ⟨f⟩ := hB.nonempty_homeomorph hB'
  obtain ⟨k, -, -⟩ := h.exists_homeomorph_of_section hp hb HalfTurn.orientation f hs
  exact isHalfTurnManifold_halfTurn.map fun e => k.trans e

open Manifold in
/-- **The symbol over the projective plane with two pairs of multiplicity two.** -/
theorem HasInvariants.isHantzscheWendt [ConnectedSpace M] (h : S.HasInvariants o I)
    (hI : I.IsNormalised) (ho : I.orientableBase = false) (hg : I.genus = 1)
    (hc : Multiset.card I.pairs = 2) (h2 : ∀ x ∈ I.pairs, x.1 = 2) (he : I.eulerSum = 0) :
    IsHantzscheWendt M := by
  obtain ⟨S', ⟨q, hq, hker⟩, hcard, hexc, hsymm⟩ := exists_hantzscheWendt_fibration
  have : ConnectedSpace HantzscheWendt :=
    HantzscheWendt.proj_surjective.connectedSpace HantzscheWendt.isLocalHomeomorph_proj.continuous
  have := S'.t2Space_fibreSpace
  obtain ⟨k⟩ := h.nonempty_homeomorph_of_symmetric hI he h2 HantzscheWendt.orientation S'
    (by rw [ho, if_neg (by simp), hg]
        exact Surface.isNonorientableOfGenus_one_of_inversion_glide hq hker)
    (hcard.trans hc.symm) hexc (hsymm _)
  obtain ⟨f, hf, hfk⟩ := isHantzscheWendt_quotient
  exact ⟨k.symm ∘ f, k.symm.isQuotientMap.comp hf,
    fun x y => k.symm.injective.eq_iff.trans (hfk x y)⟩

end SeifertFibration

end Manifold3
