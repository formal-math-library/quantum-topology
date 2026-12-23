import Canon.Lemmas.Checks.FactorizationHomology.FramedManifold
import Canon.Lemmas.FactorizationHomology.FramedManifold
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.TangentFramingContinuous
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Manifold.ClosedTangentFramed
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Closed framed manifolds, abstract and embedded

A closed framed `n`-manifold is given abstractly, by `Manifold.ClosedTangentFramed`, or inside some
`ℝ^r × ℝ^n`, by `FactorizationHomology.FramedManifold` with a compact support. Every abstract one is
carried to an embedded one by a smooth embedding, every compact embedded one arises so, and it
determines the abstract one up to a diffeomorphism that keeps the framings.
-/

open Set Function Topology FactorizationHomology HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.FramedPlacement

variable {n r : ℕ} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}

/-- The smooth embedding `j` carries the closed framed manifold `X` to the embedded framed
manifold `M`: the vectors of the frames of `X` go to the vectors with the same coordinates. -/
structure Places (X : Manifold.ClosedTangentFramed I) (M : FramedManifold n)
    (j : X.carrier → (Fin r → ℝ) × (Fin n → ℝ)) : Prop where
  /-- The map is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j
  /-- It is injective, hence an embedding, since `X` is compact. -/
  injective : Injective j
  /-- Its differentials are injective. -/
  injective_mfderiv : ∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)
  /-- It carries the framing of `X` to that of `M`. -/
  graph_eq : M.graph = {g | ∃ x v, g = (toInf r n (j x), toInf r n
    (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (X.framing x v)), WithLp.ofLp v)}

/-- **Every closed framed manifold is carried to an embedded one**, by Whitney's theorem. -/
theorem exists_places (X : Manifold.ClosedTangentFramed I) :
    ∃ (M : FramedManifold n) (r : ℕ) (j : X.carrier → (Fin r → ℝ) × (Fin n → ℝ)),
      Places X M j := by
  obtain ⟨r, e₀, he₀, hemb₀, hd₀⟩ := exists_embedding_euclidean_of_compact (I := I) (M := X.carrier)
  let L : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.inl ℝ _ _).comp (EuclideanSpace.equiv (Fin r) ℝ : _ →L[ℝ] (Fin r → ℝ))
  have hL : Injective L := fun x y h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  have he : ContMDiff I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (L ∘ e₀) :=
    L.contDiff.contMDiff.comp he₀
  have hemb : IsClosedEmbedding (L ∘ e₀) :=
    (L.toLinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hL)).comp hemb₀
  have hd : ∀ x, Injective (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (L ∘ e₀) x) := fun x => by
    rw [(L.hasMFDerivAt.comp x (he₀.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact hL.comp (hd₀ x)
  let W := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hφ : IsHomeomorph fun p : TangentBundle I X.carrier =>
      ((p.1, ((X.framing p.1).symm.trans W) p.2) : X.carrier × (Fin n → ℝ)) :=
    isHomeomorph_iff_exists_inverse.2 ⟨(continuous_fst.comp X.isTangentFraming.2).prodMk
        ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp X.isTangentFraming.2)),
      fun q => ⟨q.1, X.framing q.1 (W.symm q.2)⟩,
      fun p => congrArg (Bundle.TotalSpace.mk p.1) ((X.framing p.1).apply_symm_apply p.2),
      fun q => Prod.ext rfl (congrArg W ((X.framing q.1).symm_apply_apply (W.symm q.2))),
      X.isTangentFraming.1.comp
        (continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp continuous_snd))⟩
  obtain ⟨ψ, hψ, hψφ⟩ := Checks.exists_framing_range (φ := fun x => (X.framing x).symm.trans W)
    he hemb hd hφ
  refine ⟨⟨_, r, range (L ∘ e₀), ψ, ?_, hψ, rfl⟩, r, L ∘ e₀, he, hemb.injective, hd, ?_⟩
  · simpa using isSubmanifold_range_of_isClosedEmbedding he hemb hd
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, x, rfl⟩, u, rfl⟩
      refine ⟨x, W.symm (ψ _ u), ?_⟩
      have h := (hψφ x (ψ _ u)).symm.trans (congrArg Subtype.val ((ψ _).symm_apply_apply u))
      exact Prod.ext rfl (Prod.ext (congrArg (toInf r n) h.symm) rfl)
    · rintro _ ⟨x, v, rfl⟩
      refine ⟨⟨_, x, rfl⟩, (ψ _).symm (W v), ?_⟩
      rw [(ψ _).apply_symm_apply]
      exact Prod.ext rfl (Prod.ext (congrArg (toInf r n) (hψφ x (W v)).symm) rfl)

/-- **Every compact framed submanifold arises from a closed framed manifold.** -/
theorem exists_places_of_isCompact (M : FramedManifold n) (hM : IsCompact M.support) :
    ∃ (X : Manifold.ClosedTangentFramed (𝓡 n)) (r : ℕ)
      (j : X.carrier → (Fin r → ℝ) × (Fin n → ℝ)), Places X M j := by
  obtain ⟨G, r, S, φ, hS, hφ, rfl⟩ := M
  have hc : CompactSpace S := by
    refine isCompact_iff_compactSpace.1 ((isEmbedding_toInf r n).isInducing.isCompact_iff.2 ?_)
    convert hM
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, _, ⟨y, hy⟩, 0, rfl⟩
    · rintro ⟨u, v, y, w, h⟩
      exact ⟨y, y.2, (congrArg Prod.fst h).symm⟩
  let ι : S → (Fin r → ℝ) × (Fin n → ℝ) := Subtype.val
  have hι : range ι = S := Subtype.range_val
  obtain ⟨cs, hman, hsm, hinj, htan, hA⟩ := exists_chartedSpace_of_isSubmanifold (ι := ι)
    IsEmbedding.subtypeVal (hι.symm ▸ hS)
  let D : ∀ y : S, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun y =>
    (mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ι y).toLinearMap
  have hT : ∀ y : S, tangentSpace S (y : (Fin r → ℝ) × (Fin n → ℝ)) = (D y).range := fun y => by
    ext v
    have h := htan y v
    rw [hι] at h
    exact h
  let W := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let F : ∀ y : S, EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) y := fun y =>
    W.trans ((φ y).symm.trans ((LinearEquiv.ofEq _ _ (hT y)).trans
      (LinearEquiv.ofInjective (D y) (hinj y)).symm))
  have hF : ∀ y v, D y (F y v) = ((φ y).symm (W v) : (Fin r → ℝ) × (Fin n → ℝ)) := fun y v =>
    congrArg Subtype.val ((LinearEquiv.ofInjective (D y) (hinj y)).apply_symm_apply
      (LinearEquiv.ofEq _ _ (hT y) ((φ y).symm (W v))))
  have hφc : Continuous fun q : S × (Fin n → ℝ) =>
      ((φ q.1).symm q.2 : (Fin r → ℝ) × (Fin n → ℝ)) := by
    have h : Continuous fun q => ((hφ.homeomorph _).symm q).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp (hφ.homeomorph _).symm.continuous)
    refine h.congr fun q => ?_
    rw [show (hφ.homeomorph _).symm q = ⟨(q.1, ((φ q.1).symm q.2 : _)), ((φ q.1).symm q.2).2⟩ from
      (Homeomorph.symm_apply_eq _).2 (Prod.ext rfl ((φ q.1).apply_symm_apply q.2).symm)]
  have hFc : Manifold.IsTangentFraming F := .of_continuous <| by
    refine continuous_iff_continuousAt.2 fun q₀ =>
      (FiberBundle.continuousAt_totalSpace _ _).2 ⟨continuous_fst.continuousAt, ?_⟩
    obtain ⟨A, hA⟩ := hA q₀.1
    have h1 : Continuous fun q : S × EuclideanSpace ℝ (Fin n) =>
        A ((φ q.1).symm (W q.2) : (Fin r → ℝ) × (Fin n → ℝ)) :=
      A.continuous.comp (hφc.comp (continuous_fst.prodMk
        ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))
    refine h1.continuousAt.congr ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanSpace ℝ (Fin n)) q₀.1).open_source.mem_nhds
        (mem_chart_source _ q₀.1))] with q hq
    rw [← hF]
    have h2 : tangentCoordChange (𝓡 n) q.1 q₀.1 q.1 =
        A.comp (mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ι q.1) := by
      rw [← mfderiv_chartAt_eq_tangentCoordChange hq, show
        (chartAt (EuclideanSpace ℝ (Fin n)) q₀.1 : S → EuclideanSpace ℝ (Fin n)) = A ∘ ι from
          funext hA]
      exact (A.hasMFDerivAt.comp q.1 (hsm.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (congrArg (fun T => T (F q.1 q.2)) h2).symm
  refine ⟨{ carrier := S, framing := F, isTangentFraming := hFc }, r, ι, hsm,
    Subtype.val_injective, hinj, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, u, rfl⟩
    have h : D y (F y (W.symm (φ y u))) = u := by
      rw [hF, W.apply_symm_apply, (φ y).symm_apply_apply]
    exact ⟨y, W.symm (φ y u), Prod.ext rfl (Prod.ext (congrArg (toInf r n) h.symm) rfl)⟩
  · rintro _ ⟨y, v, rfl⟩
    refine ⟨y, (φ y).symm (W v), ?_⟩
    rw [(φ y).apply_symm_apply, ← hF]
    rfl

section Unique

variable {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {r' : ℕ} {X : Manifold.ClosedTangentFramed I} {Y : Manifold.ClosedTangentFramed I'}
  {M : FramedManifold n} {j : X.carrier → (Fin r → ℝ) × (Fin n → ℝ)}
  {j' : Y.carrier → (Fin r' → ℝ) × (Fin n → ℝ)}

/-- The change of the number of coordinates, by zeros or by leaving coordinates out. -/
def resize (r r' n : ℕ) : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin r' → ℝ) × (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun i : Fin r' =>
    if h : (i : ℕ) < r then ContinuousLinearMap.proj (⟨i, h⟩ : Fin r) else 0).prodMap (.id ℝ _)

/-- Points with one image in `ℝ^∞ × ℝ^n` differ by the change of the number of coordinates. -/
theorem resize_eq {p : (Fin r → ℝ) × (Fin n → ℝ)} {q : (Fin r' → ℝ) × (Fin n → ℝ)}
    (h : toInf r' n q = toInf r n p) : resize r r' n p = q := by
  refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd h).symm
  have h1 := congrFun (congrArg Prod.fst h) (i : ℕ)
  simp only [toInf, extendZero, i.2, dif_pos] at h1
  rw [h1]
  change (if h : (i : ℕ) < r then ContinuousLinearMap.proj (⟨i, h⟩ : Fin r) else 0 :
    (Fin r → ℝ) →L[ℝ] ℝ) p.1 = _
  split_ifs <;> rfl

/-- Two closed framed manifolds carried to one embedded manifold are related by a smooth map that
keeps the framings. -/
theorem Places.exists_contMDiff (h : Places X M j) (h' : Places Y M j') :
    ∃ f : X.carrier → Y.carrier, ContMDiff I I' ∞ f ∧
      (∀ x, toInf r' n (j' (f x)) = toInf r n (j x)) ∧
      ∀ x v, mfderiv I I' f x (X.framing x v) = Y.framing (f x) v := by
  have hg : ∀ x v, ∃ y, toInf r' n (j' y) = toInf r n (j x) ∧ toInf r' n
      (mfderiv I' 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' y (Y.framing y v)) = toInf r n
        (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x (X.framing x v)) := fun x v => by
    have hm : (toInf r n (j x), toInf r n (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x
        (X.framing x v)), WithLp.ofLp v) ∈ M.graph := h.graph_eq ▸ ⟨x, v, rfl⟩
    rw [h'.graph_eq] at hm
    obtain ⟨y, w, hw⟩ := hm
    obtain rfl : v = w := WithLp.ofLp_injective 2 (congrArg (fun g => g.2.2) hw)
    exact ⟨y, (congrArg Prod.fst hw).symm, (congrArg (fun g => g.2.1) hw).symm⟩
  choose f hf using fun x => (hg x 0).imp fun _ => And.left
  have hP : ∀ x, j' (f x) = resize r r' n (j x) := fun x => (resize_eq (hf x)).symm
  have hfc : Continuous f := by
    refine (h'.contMDiff.continuous.isClosedEmbedding h'.injective).isInducing.continuous_iff.2 ?_
    exact ((resize r r' n).continuous.comp h.contMDiff.continuous).congr fun x => (hP x).symm
  have hfs : ContMDiff I I' ∞ f := fun x =>
    Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv h'.contMDiff
      ((resize r r' n).contMDiff.comp h.contMDiff) hfc hP (h'.injective_mfderiv _)
  refine ⟨f, hfs, hf, fun x v => h'.injective_mfderiv (f x) ?_⟩
  obtain ⟨y, hy, hv⟩ := hg x v
  obtain rfl : y = f x := h'.injective (toInf_injective r' n (hy.trans (hf x).symm))
  have h1 := ((h'.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    (hfs.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [show j' ∘ f = resize r r' n ∘ j from funext hP, ((resize r r' n).hasMFDerivAt.comp x
    (h.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv] at h1
  exact (congrArg (fun T => T (X.framing x v)) h1).symm.trans (resize_eq hv)

/-- **The embedded manifold determines the closed framed manifold**, up to a diffeomorphism that
keeps the framings. -/
theorem Places.exists_diffeomorph (h : Places X M j) (h' : Places Y M j') :
    ∃ f : X.carrier ≃ₘ⟮I, I'⟯ Y.carrier,
      ∀ x v, mfderiv I I' f x (X.framing x v) = Y.framing (f x) v := by
  obtain ⟨f, hf, hfj, hfd⟩ := h.exists_contMDiff h'
  obtain ⟨g, hg, hgj, -⟩ := h'.exists_contMDiff h
  exact ⟨⟨⟨f, g, fun x => h.injective (toInf_injective r n ((hgj _).trans (hfj x))),
    fun y => h'.injective (toInf_injective r' n ((hfj _).trans (hgj y)))⟩, hf, hg⟩, hfd⟩

end Unique

end SharedLemmasB.FramedPlacement
