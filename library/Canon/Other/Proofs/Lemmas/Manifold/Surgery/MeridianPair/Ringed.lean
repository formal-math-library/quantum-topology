import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveReparam
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.Meridian
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink

/-!
# Framed links with a meridian of one component

A framed link made of a link and a meridian of one of its components is determined up to isotopy
by the link, the component and the framing numbers. It follows isotopies of the link.

## Main definitions

* `Canon.SpatialFramedLink.IsRinged`: a link together with a meridian, with given framing numbers.

## Main results

* `Canon.SpatialFramedLink.IsRinged.isIsotopicUnoriented_of_isotopy`
* `Canon.SpatialFramedLink.exists_isRinged`
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

/-- A link's meridians are carried along by isotopies. -/
theorem Link.IsMeridian.map {M M' : Link} {i : Fin M.numComponents}
    {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : M.IsMeridian i c) (ψ : AmbientIsotopy) (e : Fin M.numComponents ≃ Fin M'.numComponents)
    (hM : ∀ k, ψ.toFun 1 '' range (M.curve k) = range (M'.curve (e k))) :
    M'.IsMeridian (e i) fun t => ψ.toFun 1 (c t) := by
  obtain ⟨η, h, hc⟩ := h
  have hψ := ψ.smooth_at 1
  have hinv : ∀ x v w, fderiv ℝ (ψ.toFun 1) x v = fderiv ℝ (ψ.toFun 1) x w → v = w := fun x => by
    refine LeftInverse.injective (g := fderiv ℝ (ψ.invFun 1) (ψ.toFun 1 x)) fun v => ?_
    have h1 := ((ψ.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp x
      (hψ.differentiable (by simp) x).hasFDerivAt
    rw [show ψ.invFun 1 ∘ ψ.toFun 1 = id from funext (ψ.left_inv 1)] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
  have hd : ∀ z v, fderiv ℝ (fun z => ψ.toFun 1 (η z)) z v =
      fderiv ℝ (ψ.toFun 1) (η z) (fderiv ℝ η z v) := fun z v =>
    DFunLike.congr_fun ((hψ.differentiable (by simp) _).hasFDerivAt.comp z
      (h.smooth.differentiable (by simp) z).hasFDerivAt).fderiv v
  refine ⟨fun z => ψ.toFun 1 (η z), ⟨hψ.comp h.smooth, fun z hz v w e' => ?_,
    (ψ.injective_at 1).comp_injOn h.injOn, ?_, fun z hz hz0 hm => ?_⟩, ?_⟩
  · rw [hd, hd] at e'
    exact h.immersed z hz (hinv _ _ _ e')
  · obtain ⟨t₀, h0, hcr⟩ := h.crosses
    set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => ψ.toFun 1 (M.curve i t)
    have hγd : ∀ t, HasDerivAt γ (fderiv ℝ (ψ.toFun 1) (M.curve i t) (deriv (M.curve i) t)) t :=
      fun t => (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((M.smooth i).differentiable (by simp) t).hasDerivAt
    obtain ⟨r, g, hg⟩ := exists_circleReparam (γ := γ) (hψ.comp (M.smooth i)) (M'.smooth (e i))
      (fun t => congrArg (ψ.toFun 1) (M.periodic i t)) (M'.periodic (e i))
      (fun t e' => M.deriv_ne_zero i t (hinv _ _ 0 (by rw [map_zero, ← (hγd t).deriv, e'])))
      (M'.deriv_ne_zero (e i)) (fun s t e' => (M.eq_imp i i s t (ψ.injective_at 1 e')).2)
      (fun s t e' => (M'.eq_imp _ _ s t e').2)
      (by rw [← hM i, ← range_comp]; rfl)
    set σ : ℝ := if r then -1 else 1 with hσ
    have hg' : ∀ t, γ (σ * t) = M'.curve (e i) (g.toFun t) := fun t => by
      rw [← hg t, hσ]
      cases r <;> simp
    have hσ0 : σ * σ = 1 := by rw [hσ]; cases r <;> simp
    refine ⟨g.toFun (σ * t₀), ?_, fun z e' => ?_⟩
    · rw [← hg', ← mul_assoc, hσ0, one_mul]
      exact congrArg (ψ.toFun 1) h0
    have hL : HasDerivAt (fun t => γ (σ * t))
        (σ • fderiv ℝ (ψ.toFun 1) (M.curve i t₀) (deriv (M.curve i) t₀)) (σ * t₀) := by
      have := (hγd t₀)
      have hs : HasDerivAt (fun t => σ * t) σ (σ * t₀) := by
        simpa using (hasDerivAt_id (σ * t₀)).const_mul σ
      exact HasDerivAt.scomp (σ * t₀) (by rwa [← mul_assoc, hσ0, one_mul]) hs
    have hR : HasDerivAt (fun t => γ (σ * t))
        (deriv g.toFun (σ * t₀) • deriv (M'.curve (e i)) (g.toFun (σ * t₀))) (σ * t₀) := by
      simp only [hg']
      exact ((M'.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp (σ * t₀)
        (g.differentiable _).hasDerivAt
    have he := hL.unique hR
    rw [hd, h0] at e'
    rw [← e', ← map_smul, ← map_smul] at he
    refine hcr ((σ⁻¹ * deriv g.toFun (σ * t₀)) • z) ?_
    rw [map_smul, mul_smul, ← hinv _ _ _ he, inv_smul_smul₀ (left_ne_zero_of_mul_eq_one hσ0)]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hm
    obtain ⟨k, rfl⟩ := e.surjective k
    rw [← hM k] at hk
    obtain ⟨x, hx, hxe⟩ := hk
    exact h.avoids z hz hz0 (ψ.injective_at 1 hxe ▸ mem_iUnion.2 ⟨k, hx⟩)
  · show range (ψ.toFun 1 ∘ c) = _
    rw [range_comp, hc, ← image_comp]
    rfl

namespace SpatialFramedLink

/-- An isotopy of the points that matches the framing numbers is one of unoriented framed
links. -/
theorem isIsotopicUnoriented_of_image {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) (ψ : AmbientIsotopy)
    (hr : ∀ k, ψ.toFun 1 '' range (F.curve k) = range (G.curve (e k)))
    (hn : ∀ k, G.framingNumber (e k) = F.framingNumber k) : F.IsIsotopicUnoriented G := by
  have : ∀ k, ∃ (r : Bool) (g : CircleReparam),
      ∀ t, (F.stage ψ 1).curve k (if r then -t else t) = G.curve (e k) (g.toFun t) := fun k =>
    exists_circleReparam ((F.stage ψ 1).smooth k) (G.smooth _) ((F.stage ψ 1).periodic k)
      (G.periodic _) ((F.stage ψ 1).deriv_ne_zero k) (G.deriv_ne_zero _)
      (fun s t h => ((F.stage ψ 1).eq_imp k k s t h).2) (fun s t h => (G.eq_imp _ _ s t h).2)
      (by rw [← hr k, ← range_comp]; rfl)
  choose r g hg using this
  refine ⟨r, e, isIsotopicVia_of_framingNumber_eq (F := F.reverseComponents r) e ψ g
    (fun k t => ?_) fun k => (hn k).trans (F.framingNumber_reverseComponents r k).symm⟩
  refine Eq.trans ?_ (hg k t)
  show ψ.toFun 1 (if r k then F.curve k (-t) else F.curve k t) = _
  split_ifs <;> rfl

/-- The framed link `L` consists of the link `M`, with framing numbers `f`, and a meridian of the
component `i`, with framing number `n`. -/
def IsRinged (L : SpatialFramedLink) (M : Link) (i : Fin M.numComponents)
    (f : Fin M.numComponents → ℤ) (n : ℤ) : Prop :=
  ∃ e : Option (Fin M.numComponents) ≃ Fin L.numComponents,
    (∀ k, range (L.curve (e (some k))) = range (M.curve k) ∧
      L.framingNumber (e (some k)) = f k) ∧
    M.IsMeridian i (L.curve (e none)) ∧ L.framingNumber (e none) = n

variable {L L' : SpatialFramedLink} {M M' : Link} {i : Fin M.numComponents}
  {f : Fin M.numComponents → ℤ} {n : ℤ}

/-- Two links with meridians on the same link with the same numbers are isotopic. -/
theorem IsRinged.isIsotopicUnoriented (h : L.IsRinged M i f n) (h' : L'.IsRinged M i f n) :
    L.IsIsotopicUnoriented L' := by
  obtain ⟨e, he, ⟨η, hη, hc⟩, hn⟩ := h
  obtain ⟨e', he', ⟨η', hη', hc'⟩, hn'⟩ := h'
  obtain ⟨G, ρ, hG, hρ, hax, hemb, hav⟩ := M.exists_frameMap i
  obtain ⟨ψ, hψ, hψc⟩ := hη.exists_ambientIsotopy hG hax hemb hav hρ
  obtain ⟨ψ', hψ', hψc'⟩ := hη'.exists_ambientIsotopy hG hax hemb hav hρ
  have hinv : ∀ k t, ψ'.symm.toFun 1 (M.curve k t) = M.curve k t := fun k t => by
    show ψ'.invFun 1 _ = _
    conv_lhs => rw [← hψ' k t, ψ'.left_inv]
  refine isIsotopicUnoriented_of_image (e.symm.trans e') (ψ.trans ψ'.symm) (fun j => ?_)
    fun j => ?_
  all_goals
    obtain ⟨x, rfl⟩ := e.surjective j
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  · show (ψ'.symm.toFun 1 ∘ ψ.toFun 1) '' _ = _
    rcases x with _ | k
    · rw [hc, hc', image_comp, hψc, ← hψc', ← image_comp,
        show ψ'.symm.toFun 1 ∘ ψ'.toFun 1 = id from funext (ψ'.left_inv 1), image_id]
    · rw [(he k).1, (he' k).1, ← range_comp]
      exact congrArg range (funext fun t => (congrArg _ (hψ k t)).trans (hinv k t))
  · rcases x with _ | k
    · rw [hn, hn']
    · rw [(he k).2, (he' k).2]

/-- An isotopy carries a link with a meridian to one with a meridian of the image. -/
theorem IsRinged.map (h : L.IsRinged M i f n) (ψ : AmbientIsotopy)
    (e : Fin M.numComponents ≃ Fin M'.numComponents)
    (hM : ∀ k, ψ.toFun 1 '' range (M.curve k) = range (M'.curve (e k))) :
    (L.stage ψ 1).IsRinged M' (e i) (f ∘ e.symm) n := by
  obtain ⟨e₀, he, hc, hn⟩ := h
  have hnum : ∀ j, (L.stage ψ 1).framingNumber j = L.framingNumber j := fun j =>
    framingNumber_eq_of_isotopy (F := L) (G := L.stage ψ 1) (Equiv.refl _) ψ (fun _ => .id)
      (fun _ _ => rfl) (fun k => ((L.stage ψ 1).isFraming k).homotopic_refl) j
  refine ⟨(Equiv.optionCongr e.symm).trans e₀, fun k => ⟨?_, ?_⟩, hc.map ψ e hM, ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective k
    show range (ψ.toFun 1 ∘ L.curve (e₀ ((some (e k)).map e.symm))) = _
    rw [Option.map_some, e.symm_apply_apply, range_comp, (he k).1, hM]
  · exact (hnum _).trans (he (e.symm k)).2
  · exact (hnum _).trans hn

/-- Links with meridians follow isotopies of the links. -/
theorem IsRinged.isIsotopicUnoriented_of_isotopy {f' : Fin M'.numComponents → ℤ}
    (h : L.IsRinged M i f n) (ψ : AmbientIsotopy)
    (e : Fin M.numComponents ≃ Fin M'.numComponents) (h' : L'.IsRinged M' (e i) f' n)
    (hM : ∀ k, ψ.toFun 1 '' range (M.curve k) = range (M'.curve (e k)))
    (hf : ∀ k, f' (e k) = f k) : L.IsIsotopicUnoriented L' := by
  have hs := h.map ψ e hM
  rw [show f ∘ e.symm = f' from funext fun k => by simp [← hf (e.symm k)]] at hs
  exact ((show L.IsIsotopic (L.stage ψ 1) from
    ⟨Equiv.refl _, ψ, fun _ => .id, fun _ _ => rfl,
      fun k => ((L.stage ψ 1).isFraming k).homotopic_refl⟩).isIsotopicUnoriented).trans
      (hs.isIsotopicUnoriented h')

/-- Every component has a meridian, with any framing numbers. -/
theorem exists_isRinged (M : Link) (i : Fin M.numComponents) (f : Fin M.numComponents → ℤ)
    (n : ℤ) : ∃ L : SpatialFramedLink, L.IsRinged M i f n := by
  obtain ⟨G, ρ, hG, hρ, hax, hemb, hav⟩ := M.exists_frameMap i
  have hd := Link.isMeridianDisc_tube hG hax hemb hav hρ
  have hx := hd.isExtraCurve (right_mem_Ioc.2 one_pos)
  obtain ⟨v, hv, hn⟩ := exists_framingNumber_eq_apply (Link.snoc hx)
    (Fin.snoc (α := fun _ => ℤ) f n)
  refine ⟨⟨_, v, hv⟩, (finSuccEquivLast).symm, fun k => ⟨?_, ?_⟩, ⟨_, hd, ?_⟩, ?_⟩
  · refine (congrArg (fun j => range ((Link.snoc hx).curve j))
      (finSuccEquivLast_symm_some k)).trans ?_
    exact congrArg range (Fin.snoc_castSucc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) _ _ k)
  · refine (hn _).trans ((congrArg (Fin.snoc (α := fun _ => ℤ) f n)
      (finSuccEquivLast_symm_some k)).trans ?_)
    exact Fin.snoc_castSucc (α := fun _ => ℤ) _ _ k
  · show range (Fin.snoc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) M.curve _ (Fin.last _)) = _
    rw [Fin.snoc_last, ← range_rimPoint, ← range_comp]
    simp [Function.comp_def]
  · exact (hn _).trans (Fin.snoc_last (α := fun _ => ℤ) _ _)

end SpatialFramedLink

end Canon
