import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Universal
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Locality
import Canon.Lemmas.MainEquivalence.Connected.LiftDifference
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# One chart through finitely many framed bundles

The bundles with a frame of the sections of a twist are a quasi-affine scheme. So any finitely many
of them lie in one affine open part of it, which is one of the universal framed families.

## Main results

* `ClassicalLanglands.BunG.exists_universalFrames_of_points`: the chart.
* `ClassicalLanglands.BunG.UniversalFrames.isVersalFamily`: universal framed families are versal.
-/

noncomputable section

open TensorProduct Matrix RightComodule
open HopfAlgebra (IsSelfPairing)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- An ideal that vanishes at none of finitely many points contains an element that vanishes at none
of them. -/
theorem Ideal.exists_mem_forall_apply_ne_zero {k P : Type*} [Field k] [CommRing P] [Algebra k P]
    {ι : Type*} [Finite ι] {I : Ideal P} {φ : ι → P →ₐ[k] k} (h : ∀ i, ∃ x ∈ I, φ i x ≠ 0) :
    ∃ x ∈ I, ∀ i, φ i x ≠ 0 := by
  have := Fintype.ofFinite ι
  by_contra! hne
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a⟩⟩
  · exact hι.elim (hne 0 I.zero_mem).choose
  · obtain ⟨i, -, hi⟩ := (Ideal.subset_union_prime (s := Finset.univ)
      (f := fun i ↦ RingHom.ker (φ i)) a a fun i _ _ _ ↦ RingHom.ker_isPrime _).1 fun x hx ↦ by
        simpa using hne x hx
    obtain ⟨x, hx, hx'⟩ := h i
    exact hx' (hi hx)

namespace ClassicalLanglands.BunG

open TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n a : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {C : TwoChartCurve k} {m : ℤ}

/-- **Universal framed families are versal.** -/
theorem UniversalFrames.isVersalFamily (F : UniversalFrames C c m a) (i : F.ι)
    (hc : FDComod.IsComatrix (k := k) c) : (F.U i).IsVersalFamily := fun K _ _ _ _ φ _ q ↦ by
  have hf : Function.Surjective (TrivSqZeroExt.fstHom k K K) := TrivSqZeroExt.fst_surjective
  have hnil : RingHom.ker (TrivSqZeroExt.fstHom k K K) ≤ nilradical (DualNumber K) := fun x hx ↦
    mem_nilradical.2 ⟨2, Ideal.mem_bot.1 (TrivSqZeroExt.kerIdeal_sq K K ▸ Ideal.pow_mem_pow hx 2)⟩
  have hjac := hnil.trans Ideal.radical_le_jacobson
  have hT := q.surjective_cech_of_ker_le hc hf hjac (φ.surjective_cech hc (F.surjective_cech i))
  obtain ⟨w, hw, hww⟩ := q.exists_frame_lift hc hf hjac (surjective_cech_mono hT (by omega))
    (φ.isFrame hc (F.surjective_cech_twist i) (F.isFrame i))
  obtain ⟨ψ, h, -, hψ, hm⟩ := F.exists_extend i hf hnil hT hw q φ hww
  exact ⟨ψ, h, hψ, hm⟩

section insert

variable (F : UniversalFrames C c m a) {B : Type u} [CommRing B]
  [Algebra k B] [Algebra.FinitePresentation k B] {V : TwoChartTorsor H C B}
  {v : Fin a → V.P₀.rows c × V.P₁.rows c} (hVs : Function.Surjective (V.cech c (m - 1)))
  (hVf : V.IsFrame c m v)
  (hcov : ∀ (R : Type u) [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R)
    (w : Fin a → T.P₀.rows c × T.P₁.rows c), Function.Surjective (T.cech c (m - 1)) →
    T.IsFrame c m w → ∃ z : R, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
      (T' : TwoChartTorsor H C R') (h : Hom f T T'), IsUnit (f z) ↔
        ∃ (ψ : B →ₐ[k] R') (h' : Hom ψ V T'), ∀ j, h'.mapPair (v j) = h.mapPair (w j))
  (hext : ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (T' : TwoChartTorsor H C R')
    (ψ ψ' : B →ₐ[k] R') (h : Hom ψ V T') (h' : Hom ψ' V T'),
    (∀ j, h.mapPair (v j) = h'.mapPair (v j)) →
      ψ = ψ' ∧ h.map₀ = h'.map₀ ∧ h.map₁ = h'.map₁ ∧ h.map = h'.map)

/-- A system of universal framed families with one more member. -/
def UniversalFrames.insert : UniversalFrames C c m a where
  ι := Option F.ι
  B := fun | none => B | some i => F.B i
  commRing := fun | none => ‹_› | some i => F.commRing i
  algebra := fun | none => ‹_› | some i => F.algebra i
  finitePresentation := fun | none => ‹_› | some i => F.finitePresentation i
  U := fun | none => V | some i => F.U i
  v := fun | none => v | some i => F.v i
  surjective_cech := by
    rintro (_ | i) <;> dsimp only
    exacts [hVs, F.surjective_cech i]
  isFrame := by
    rintro (_ | i) <;> dsimp only
    exacts [hVf, F.isFrame i]
  cover R _ _ T w hTs hTw := by
    obtain ⟨g, hg, hgcov⟩ := F.cover R T w hTs hTw
    obtain ⟨z, hz⟩ := hcov R T w hTs hTw
    refine ⟨fun | none => z | some i => g i, ?_, ?_⟩
    · refine top_le_iff.1 (hg.symm.le.trans (Ideal.span_mono ?_))
      rintro _ ⟨i, rfl⟩
      exact ⟨some i, rfl⟩
    · rintro (_ | i) <;> dsimp only
      exacts [hz, hgcov i]
  ext := by
    rintro (_ | i) <;> dsimp only
    exacts [hext, F.ext i]

include F hVs hVf hcov hext in
/-- A universal framed family belongs to a system of them. -/
theorem UniversalFrames.exists_hom_of_isFrame : ∃ (F' : UniversalFrames C c m a) (j : F'.ι),
    ∀ (R : Type u) [CommRing R] [Algebra k R] (T : TwoChartTorsor H C R) (x : B →ₐ[k] R)
      (e : Hom x V T), ∃ (x' : F'.B j →ₐ[k] R) (e' : Hom x' (F'.U j) T),
        e'.mapPair ∘ F'.v j = e.mapPair ∘ v :=
  ⟨F.insert hVs hVf hcov hext, none, fun _ _ _ _ x e ↦ ⟨x, e, rfl⟩⟩

end insert

/-- In a family over a noetherian ring the parameters where given sections of the twist `m` form a
frame without first cohomology at `m - 1` are those where some member of an ideal is invertible. -/
theorem TwoChartTorsor.exists_frameIdeal {R : Type u} [CommRing R] [Algebra k R]
    [IsNoetherianRing R] (hc : FDComod.IsComatrix (k := k) c) {T : TwoChartTorsor H C R}
    {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : ∀ i, v i ∈ T.sections c m) :
    ∃ I : Ideal R,
      (∀ g ∈ I, ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f : R →ₐ[k] R')
        (T' : TwoChartTorsor H C R') (h : Hom f T T'), IsUnit (f g) →
          Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ v)) ∧
      ∀ (K : Type u) [Field K] [Algebra k K] (f₀ : R →ₐ[k] K) (T₀ : TwoChartTorsor H C K)
        (h₀ : Hom f₀ T T₀), Function.Surjective (T₀.cech c (m - 1)) →
          T₀.IsFrame c m (h₀.mapPair ∘ v) → ∃ g ∈ I, f₀ g ≠ 0 := by
  obtain ⟨t, ht, htK⟩ := exists_frameLocus (m := m) hc hv
  refine ⟨Ideal.span t, fun g hg R' _ _ f T' h hu ↦ ?_, fun K _ _ f₀ T₀ h₀ h₁ h₂ ↦ ?_⟩
  · have hspan : Ideal.span (f '' t) = ⊤ := by
      refine Ideal.eq_top_of_isUnit_mem _ ?_ hu
      rw [← Ideal.map_span]
      exact Ideal.mem_map_of_mem f hg
    have hloc (r) (hr : r ∈ f '' t) : ∃ (V : TwoChartTorsor H C (Localization.Away r))
        (h' : Hom (IsScalarTower.toAlgHom k R' (Localization.Away r)) T' V),
        Function.Surjective (V.cech c (m - 1)) ∧ V.IsFrame c m (h'.mapPair ∘ h.mapPair ∘ v) := by
      obtain ⟨y, hy, rfl⟩ := hr
      obtain ⟨V, ⟨h'⟩⟩ := T'.exists_hom (IsScalarTower.toAlgHom k R' (Localization.Away (f y)))
      obtain ⟨h₁, h₂⟩ := ht y hy _ _ V (h'.comp h) (IsLocalization.Away.algebraMap_isUnit (f y))
      exact ⟨V, h', h₁, h₂⟩
    have hs : Function.Surjective (T'.cech c (m - 1)) :=
      LanglandsSpectral.surjective_cech_of_span hc hspan fun r hr ↦ by
        obtain ⟨V, h', h₁, -⟩ := hloc r hr
        exact ⟨V, h', h₁⟩
    refine ⟨hs, LanglandsSpectral.isFrame_of_span hc hspan (surjective_cech_mono hs (by omega))
      (fun j ↦ h.mapPair_mem_sections (hv j)) fun r hr ↦ ?_⟩
    obtain ⟨V, h', -, h₂⟩ := hloc r hr
    exact ⟨V, h', h₂⟩
  · obtain ⟨g, hg, hg'⟩ := htK K f₀ T₀ h₀ h₁ h₂
    exact ⟨g, Ideal.subset_span hg, hg'⟩

/-- **One chart through finitely many framed bundles.** -/
theorem exists_universalFrames_of_points [Algebra.FiniteType k H] (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {ι : Type*} [Finite ι] {T : ι → TwoChartTorsor H C k}
    {w : ∀ i, Fin a → (T i).P₀.rows c × (T i).P₁.rows c}
    (hT : ∀ i, Function.Surjective ((T i).cech c (m - 1))) (hw : ∀ i, (T i).IsFrame c m (w i)) :
    ∃ (F : UniversalFrames C c m a) (j : F.ι), ∀ i, ∃ (x : F.B j →ₐ[k] k)
      (h : Hom x (F.U j) (T i)), h.mapPair ∘ F.v j = w i := by
  classical
  obtain ⟨P, _, _, _, G₀, G₁, hG, hGn, huniv⟩ := C.exists_matrixAlgebra (2 * m) a (n + 1)
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  have hext : ∀ (R : Type u) [CommRing R] [Algebra k R] (χ χ' : P →ₐ[k] R),
      G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)) =
        G₀.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₀)) →
      G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)) =
        G₁.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₁)) → χ = χ' := by
    intro R _ _ χ χ' e₀ e₁
    refine (huniv R _ _ (hG.map χ') fun f f' ↦ ⟨?_, ?_⟩).unique ⟨e₀, e₁⟩ ⟨rfl, rfl⟩ <;>
      rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    · rw [(hGn f f').1, map_zero]
    · rw [(hGn f f').2, map_zero]
  have hgen (i : ι) := isGenerating_of_isFrame hc (hT i) (hw i)
  obtain ⟨s, hs, hsK⟩ := TwoChartCurve.exists_rankLocus hG n
  choose φ hφ using fun i ↦
    exists_isGram_point (P := P) (G₀ := G₀) (G₁ := G₁) hσ (hw i).mem (huniv k)
  obtain ⟨g, hg, hgφ⟩ := Ideal.exists_mem_forall_apply_ne_zero (I := Ideal.span s) (φ := φ)
    fun i ↦ by
      obtain ⟨x, hx, hx'⟩ := hsK k (φ i)
        (HopfAlgebra.AffineTorsor.span_det_gram_eq_top (hφ i).1 hc (hgen i).1)
        (HopfAlgebra.AffineTorsor.span_det_gram_eq_top (hφ i).2 hc (hgen i).2)
      exact ⟨x, Ideal.subset_span hx, hx'⟩
  have hgJ {B : Type u} [CommRing B] [Algebra P B] {J : Ideal B}
      (h : ∀ x ∈ s, algebraMap P B x ∈ J) : algebraMap P B g ∈ J :=
    (Ideal.span_le.2 h : Ideal.span s ≤ J.comap (algebraMap P B)) hg
  obtain ⟨B, _, _, κ, U, v, hfp, hκ, hv, hvgen, hgram, hB⟩ := exists_gramAlgebra_away hσ hc hμ htop
    hG hGn (hgJ fun x hx ↦ (hs x hx).1) (hgJ fun x hx ↦ (hs x hx).2)
  have hU : IsGramFamily σ m G₀ G₁ g κ U v := ⟨hκ, hv, hvgen, hgram, hB⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  choose x hx using fun i ↦ (hU.existsUnique k (φ i) (T i) (w i) (IsUnit.mk0 _ (hgφ i)) (hw i).mem
    (hgen i) (hφ i)).exists
  choose e he using fun i ↦ (hx i).2
  have he' (i : ι) : (e i).mapPair ∘ v = w i := funext (he i)
  obtain ⟨I, hI, hIK⟩ := exists_frameIdeal (m := m) hc hv
  obtain ⟨g', hg', hgx⟩ := Ideal.exists_mem_forall_apply_ne_zero fun i ↦
    hIK k (x i) (T i) (e i) (hT i) ((he' i).symm ▸ hw i)
  obtain ⟨V, ⟨hV⟩⟩ := U.exists_hom (IsScalarTower.toAlgHom k B (Localization.Away g'))
  obtain ⟨hVs, hVf⟩ := hI g' hg' _ _ V hV (IsLocalization.Away.algebraMap_isUnit g')
  obtain ⟨F, -⟩ := exists_universalFrames (C := C) hσ hc hμ htop m a
  obtain ⟨F', j, hF'⟩ := F.exists_hom_of_isFrame hVs hVf (fun R _ _ T w hTs hTw ↦ by
    obtain ⟨χ, hχ⟩ := exists_isGram_point (P := P) (G₀ := G₀) (G₁ := G₁) hσ hTw.mem (huniv R)
    obtain ⟨z, hz⟩ := hU.exists_isUnit_iff_away hext hc hV hTw.mem
      (isGenerating_of_isFrame hc hTs hTw) hχ
    exact ⟨z, fun R' _ _ f T' h ↦ (hz R' f T' h).1⟩)
    fun R' _ _ T' φ φ' h h' ↦ hU.eq_of_mapPair_eq_away hext hc htop hV h h'
  refine ⟨F', j, fun i ↦ ?_⟩
  obtain ⟨y, f, -, hf⟩ := hV.exists_hom_away (c := c) (e i) (IsUnit.mk0 _ (hgx i))
  obtain ⟨y', f', hf'⟩ := hF' k (T i) y f
  exact ⟨y', f', hf'.trans (funext fun j ↦ (hf (v j)).trans (he i j))⟩

end ClassicalLanglands.BunG
