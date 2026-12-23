import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Ambient
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyLifting
import Canon.Lemmas.MainEquivalence.Reduction.NormalBundle

/-!
# Families induced from a subgroup are smooth over the stack of bundles

Let `P` be a closed subgroup of a reductive group `G` over an algebraically closed field of
characteristic zero. If a family of `P`-torsors on a curve is smooth over the stack of `P`-torsors
and its normal bundle, associated with `Lie G / Lie P`, has no first cohomology, then the induced
family of `G`-torsors is smooth over the stack of `G`-torsors.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.HasThickeningLifts`: the lifting property of families.

## Main results

* `LanglandsSpectral.FamilyAlong.hasThickeningLifts`: it passes to the induced family.
-/

noncomputable section

universe u

open RightComodule HopfAlgebra
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H'] [HopfAlgebra k H']
  {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

/-- Maps from the family lift along square-zero thickenings of their targets. -/
def ClassicalLanglands.BunG.TwoChartTorsor.HasThickeningLifts (T : TwoChartTorsor H C R) : Prop :=
  ∀ ⦃B B₀ : Type u⦄ [CommRing B] [Algebra k B] [CommRing B₀] [Algebra k B₀] (p : B →ₐ[k] B₀),
    Function.Surjective p → RingHom.ker p.toRingHom ^ 2 = ⊥ →
      ∀ (E : TwoChartTorsor H C B) (E₀ : TwoChartTorsor H C B₀) (q : TwoChartTorsor.Hom p E E₀)
        (φ₀ : R →ₐ[k] B₀) (f : TwoChartTorsor.Hom φ₀ T E₀),
        ∃ (φ : R →ₐ[k] B) (F : TwoChartTorsor.Hom φ T E),
          p.comp φ = φ₀ ∧ (q.comp F).maps = f.maps

namespace LanglandsSpectral

variable {π : H →ₐc[k] H'}

/-- Composites of commuting maps commute. -/
theorem FamilyAlong.Commutes.trans {R' R'' : Type u} [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] {f : R →ₐ[k] R'} {g : R' →ₐ[k] R''} {T : TwoChartTorsor H C R}
    {U : TwoChartTorsor H' C R} {r : FamilyAlong π T U} {T' : TwoChartTorsor H C R'}
    {U' : TwoChartTorsor H' C R'} {r' : FamilyAlong π T' U'} {T'' : TwoChartTorsor H C R''}
    {U'' : TwoChartTorsor H' C R''} {r'' : FamilyAlong π T'' U''} {a : TwoChartTorsor.Hom f T T'}
    {a' : TwoChartTorsor.Hom f U U'} (h : r.Commutes r' a a') {b : TwoChartTorsor.Hom g T' T''}
    {b' : TwoChartTorsor.Hom g U' U''} (h' : r'.Commutes r'' b b') :
    r.Commutes r'' (b.comp a) (b'.comp a') := by
  refine ⟨?_, ?_, ?_⟩
  · show r''.hom₀.toAlgHom.comp (b.map₀.comp a.map₀) = (b'.map₀.comp a'.map₀).comp r.hom₀.toAlgHom
    rw [← AlgHom.comp_assoc, h'.comp₀, AlgHom.comp_assoc, h.comp₀, AlgHom.comp_assoc]
  · show r''.hom₁.toAlgHom.comp (b.map₁.comp a.map₁) = (b'.map₁.comp a'.map₁).comp r.hom₁.toAlgHom
    rw [← AlgHom.comp_assoc, h'.comp₁, AlgHom.comp_assoc, h.comp₁, AlgHom.comp_assoc]
  · show r''.hom.toAlgHom.comp (b.map.comp a.map) = (b'.map.comp a'.map).comp r.hom.toAlgHom
    rw [← AlgHom.comp_assoc, h'.comp, AlgHom.comp_assoc, h.comp, AlgHom.comp_assoc]

/-- Maps of families that commute with one map of reductions are equal. -/
theorem FamilyAlong.maps_eq_of_commutes_left {n : ℕ} {c : Fin n → Fin n → H}
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {R' : Type u} [CommRing R'] [Algebra k R'] {f g : R →ₐ[k] R'} (hfg : f = g)
    {T : TwoChartTorsor H C R} {U : TwoChartTorsor H' C R} {r : FamilyAlong π T U}
    {T' : TwoChartTorsor H C R'} {U' : TwoChartTorsor H' C R'} {r' : FamilyAlong π T' U'}
    {a : TwoChartTorsor.Hom f T T'} {a' : TwoChartTorsor.Hom f U U'} (ha : r.Commutes r' a a')
    {b : TwoChartTorsor.Hom g T T'} {b' : TwoChartTorsor.Hom g U U'} (hb : r.Commutes r' b b')
    (h : a'.maps = b'.maps) : a.maps = b.maps := by
  subst hfg
  simp only [TwoChartTorsor.Hom.maps, Prod.mk.injEq] at h ⊢
  refine ⟨congrArg AffineTorsor.Hom.toAlgHom ((r.hom₀.existsUnique_map hσ hc hμ htop r'.hom₀
      b'.hom₀).unique (y₁ := a.hom₀) (y₂ := b.hom₀) ?_ ?_),
    congrArg AffineTorsor.Hom.toAlgHom ((r.hom₁.existsUnique_map hσ hc hμ htop r'.hom₁
      b'.hom₁).unique (y₁ := a.hom₁) (y₂ := b.hom₁) ?_ ?_),
    congrArg AffineTorsor.Hom.toAlgHom ((r.hom.existsUnique_map hσ hc hμ htop r'.hom
      b'.homOverlap).unique (y₁ := a.homOverlap) (y₂ := b.homOverlap) ?_ ?_)⟩
  · exact ha.comp₀.trans (congrArg (·.comp r.hom₀.toAlgHom) h.1)
  · exact hb.comp₀
  · exact ha.comp₁.trans (congrArg (·.comp r.hom₁.toAlgHom) h.2.1)
  · exact hb.comp₁
  · exact ha.comp.trans (congrArg (·.comp r.hom.toAlgHom) h.2.2)
  · exact hb.comp

variable [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H] [Algebra.Smooth k H']

/-- **Families induced from a subgroup are smooth over the stack of bundles** if the families of the
subgroup are and the normal bundle has no first cohomology. -/
theorem FamilyAlong.hasThickeningLifts {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (hπ : Function.Surjective π) {T : TwoChartTorsor H C R} {U : TwoChartTorsor H' C R}
    (r : FamilyAlong π T U) (hU : U.HasThickeningLifts) {n m : ℕ}
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {c : Fin n → Fin n → H}
    {d : Fin m → Fin m → H'} {M : Matrix (Fin n) (Fin m) k}
    (hM : IsNormalMatrix π b c d M) (hs : Function.Surjective (U.cech d 0)) :
    T.HasThickeningLifts := by
  intro B B₀ _ _ _ _ p hp sq E E₀ q φ₀ f
  -- the reduction modulo the thickening and a lift of it
  obtain ⟨U₀, ⟨g₀⟩⟩ := U.exists_hom φ₀
  obtain ⟨r₀, hr₀⟩ := r.exists_familyAlong_hom f g₀
  obtain ⟨U₁, ⟨u⟩⟩ : ∃ U₁ : TwoChartTorsor H' C B, Nonempty (TwoChartTorsor.Hom p U₁ U₀) := by
    obtain ⟨G, _, _, _, π', μ', hπ', hμ', ⟨O⟩⟩ := exists_ambient_orbitChart π hπ hμ
    have : Algebra.Smooth k G := smooth_of_charZero
    obtain ⟨N, e, σ, he, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k G
    exact O.exists_thickening_family hπ' hσ he hμ' htop U₀ hp sq
  -- the induced family and its comparison with the given one
  obtain ⟨N, e, σ, he, hσ, -, htop⟩ := exists_isSelfPairing_det_eq_one k H
  obtain ⟨T₁, ⟨r₁⟩⟩ := exists_familyAlong π hσ he hμ htop U₁
  obtain ⟨t, ht⟩ := r₁.exists_hom r₀ hσ he hμ htop u
  have hnil : RingHom.ker p ≤ nilradical B := fun x hx ↦
    mem_nilradical.2 ⟨2, Ideal.mem_bot.1 (sq ▸ Ideal.pow_mem_pow hx 2)⟩
  have hs₁ : Function.Surjective (U₁.cech d 0) := u.surjective_cech_of_ker_le hM.isComatrix_normal
    hp (hnil.trans Ideal.radical_le_jacobson) (g₀.surjective_cech hM.isComatrix_normal hs)
  obtain ⟨V, v, s, hv⟩ := exists_familyAlong_lift hμ hp sq q ht (ht.formsReduce hπ hM hp hs₁)
  obtain ⟨φ, G, hφ, hG⟩ := hU p hp sq V U₀ v φ₀ g₀
  obtain ⟨F, hF⟩ := r.exists_hom s hσ he hμ htop G
  exact ⟨φ, F, hφ, FamilyAlong.maps_eq_of_commutes_left hσ he hμ htop hφ (hF.trans hv) hr₀ hG⟩

end LanglandsSpectral

end
