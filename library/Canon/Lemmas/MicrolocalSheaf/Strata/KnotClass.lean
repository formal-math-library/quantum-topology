import Canon.Lemmas.Knot.Straightening
import Canon.Lemmas.MicrolocalSheaf.KnotConormal
import Canon.Lemmas.MicrolocalSheaf.Strata.AlongLine

/-!
# Sheaves with micro-support in the conormal bundle of a knot

The micro-support of a bounded object on three-space lies in the conormal bundle of a knot and the
zero section if and only if its cohomology sheaves are locally constant on the knot and on its
complement.

## Main results

* `MicrolocalSheaf.microClass_knotConormal_iff`.
-/

universe w

open CategoryTheory Set KnotContact TopCat.Sheaf.Microlocal DerivedCategory
open scoped Manifold

noncomputable section

namespace MicrolocalSheaf

/-- A covector at a point of a knot is conormal if it vanishes on the tangent at this point. -/
theorem mem_knotConormal_iff {K : SpaceKnot} {q : Manifold.CotangentBundle 𝓘(ℝ, Space) Space}
    {t : ℝ} (h : q.proj = K 0 t) :
    q ∈ knotConormal K ↔ (q.2 : Space →L[ℝ] ℝ) (deriv (K 0) t) = 0 := by
  refine ⟨fun ⟨s, hs, h'⟩ ↦ ?_, fun h' ↦ ⟨t, h, h'⟩⟩
  obtain ⟨-, n, hn⟩ := K.injective (h.symm.trans hs)
  have hK : (fun x ↦ K 0 (x + n * (2 * Real.pi))) = K 0 := funext ((K.periodic 0).int_mul n)
  have hd : deriv (K 0) t = deriv (K 0) s := by
    rw [show t = s + n * (2 * Real.pi) by linarith, ← deriv_comp_add_const, hK]
  exact (congrArg (q.2 : Space →L[ℝ] ℝ) hd).trans h'

variable {k : Type} [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The bounded objects with micro-support in the conormal bundle of a knot and the zero section
are those whose cohomology sheaves are locally constant on the knot and on its complement. -/
theorem microClass_knotConormal_iff (K : SpaceKnot) (F : SheafDerived k (TopCat.of Space)) :
    microClass 𝓘(ℝ, Space) (knotConormal K) F ↔ HasBoundedStalks F ∧ ∀ i : ℤ,
      IsLocallyConstantOn (X := TopCat.of Space) K.carrierᶜ ((homologyFunctor _ i).obj F) ∧
        IsLocallyConstantOn (X := TopCat.of Space) K.carrier ((homologyFunctor _ i).obj F) := by
  let W := EuclideanSpace ℝ (Fin 2)
  have hK : IsClosed K.carrier := isClosed_iUnion_of_finite fun i ↦
    ((K.periodic i).compact_of_continuous Real.two_pi_pos.ne' (K.contMDiff i).continuous).isClosed
  have hproj {q} (hq : q ∈ knotConormal K) : q.proj ∈ K.carrier := by
    obtain ⟨t, h, -⟩ := hq
    exact mem_iUnion.2 ⟨0, t, h.symm⟩
  -- coordinates in which the knot is a line
  have hs {x} (hx : x ∈ K.carrier) : ∃ g : TopCat.of (W × ℝ) ⟶ TopCat.of Space,
      IsSmoothOpenEmbedding (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) g ∧ x ∈ range g ∧
        (∀ p, g p ∈ K.carrier ↔ p.1 = 0) ∧ ∀ s q, q.proj = g (0, s) →
          (q ∈ knotConormal K ↔ (q.2 : Space →L[ℝ] ℝ)
            ((mfderiv (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) g (0, s) : W × ℝ →L[ℝ] Space)
              (0, 1)) = 0) := by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨g, hg, ht, hgK, h⟩ := exists_straightening_knot K t
    refine ⟨TopCat.ofHom ⟨g, hg.isOpenEmbedding.continuous⟩, hg, ht, hgK, fun s q hq ↦ ?_⟩
    obtain ⟨t', c, hc, h₁, h₂⟩ := h s
    have h₃ := (congrArg (q.2 : Space →L[ℝ] ℝ) h₂).trans (map_smul _ _ _)
    exact (mem_knotConormal_iff (hq.trans h₁)).trans
      ⟨fun h ↦ h₃.trans (smul_eq_zero_of_right c h), fun h ↦
        (smul_eq_zero.1 (h₃.symm.trans h)).resolve_left hc⟩
  constructor
  · intro hF
    refine ⟨hF.1, fun i ↦ ⟨isLocallyConstantOn_homology hK.isOpen_compl hF.1
      (fun q hq hqK ↦ (hF.2 hq).resolve_left fun h ↦ hqK (hproj h)) i,
        isLocallyConstantOn_of_forall_exists fun x hx ↦ ?_⟩⟩
    obtain ⟨g, hg, hxg, hgK, hgΓ⟩ := hs hx
    refine ⟨_, g, hg.isOpenEmbedding, hxg, (TopCat.Sheaf.locallyConstant _ k).prop_of_iso
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) _).mapIso (derivedPullbackHomologyIso g i F))
        (isLocallyConstantOn_of_forall_eq (I := 𝓘(ℝ, W)) (hF.1.derivedPullback g) (fun p hp ↦ ?_)
          (fun p ↦ (hgK p).1) i)⟩
    rw [hg.microSupport_derivedPullback] at hp
    obtain ⟨q, hq, h₂, h₃⟩ := hp
    rw [h₃]
    rcases hF.2 hq with h | h
    · obtain ⟨⟨w, s⟩, v⟩ := p
      obtain rfl : w = 0 := (hgK (w, s)).1 (h₂ ▸ hproj h)
      exact (hgΓ s q h₂).1 h
    · rw [show (q.2 : Space →L[ℝ] ℝ) = 0 from h]
      rfl
  · rintro ⟨hb, hF⟩
    have hU {q} (hq : q ∈ microSupport 𝓘(ℝ, Space) F) (hqK : q.proj ∉ K.carrier) : q.2 = 0 := by
      obtain ⟨i, hi⟩ := exists_mem_microSupport_homology hb hq
      exact eq_zero_of_mem_microSupport hK.isOpen_compl (hF i).1 hi hqK
    refine ⟨hb, fun q hq ↦ ?_⟩
    by_cases hqK : q.proj ∈ K.carrier
    · obtain ⟨g, hg, ⟨⟨w, s⟩, hp⟩, hgK, hgΓ⟩ := hs hqK
      obtain rfl : w = 0 := (hgK (w, s)).1 (by rwa [hp])
      have hS : g ⁻¹' K.carrier = {p : W × ℝ | p.1 = 0} := ext hgK
      refine .inl ((hgΓ s q hp.symm).2 (eq_zero_of_isLocallyConstantOn_fibre (I := 𝓘(ℝ, W)) (0 : W)
        (hb.derivedPullback g) (fun p hp h ↦ ?_) (fun i ↦ ?_)
        (q := ⟨(0, s), (q.2 : Space →L[ℝ] ℝ).comp
          (mfderiv (𝓘(ℝ, W).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) g (0, s) : W × ℝ →L[ℝ] Space)⟩) ?_))
      · rw [hg.microSupport_derivedPullback] at hp
        obtain ⟨q', hq', h₂, h₃⟩ := hp
        rw [h₃, show (q'.2 : Space →L[ℝ] ℝ) = 0 from hU hq' fun h' ↦ h ((hgK p.proj).1 (h₂ ▸ h'))]
        rfl
      · exact (TopCat.Sheaf.locallyConstant _ k).prop_of_iso ((TopCat.Sheaf.pullback
          (ModuleCat.{0} k) _).mapIso (derivedPullbackHomologyIso g i F).symm)
            (hS ▸ (hF i).2.pullback g)
      · rw [hg.microSupport_derivedPullback]
        exact ⟨q, hq, hp.symm, rfl⟩
    · exact .inr (hU hq hqK)

end MicrolocalSheaf
