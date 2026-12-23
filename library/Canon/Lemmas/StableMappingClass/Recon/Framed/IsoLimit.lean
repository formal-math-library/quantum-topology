/-
Isomorphisms of framed curves in converging families converge.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.Fields
import Canon.Lemmas.StableMappingClass.Recon.Framed.Limit
import Canon.Lemmas.StableMappingClass.Recon.Framed.VectorRigidity

/-!
# Limits of isomorphisms of framed curves

Isomorphisms between the framed curves of two framed families at converging parameters and
scalars tend along a subsequence to an isomorphism of the limiting framed curves.  With a mark
there is only one of these, so they tend to it.

## Main results

* `StableMappingClass.Recon.Framing.tendsto_smul_vector`.
* `StableMappingClass.Recon.IsFramedIso.unique`.
* `StableMappingClass.Recon.exists_subseq_tendsToMap_isFramedIso`.
* `StableMappingClass.Recon.tendsToMap_of_isFramedIso`.
* `StableMappingClass.Recon.smul_classMap_eq_of_tendsto`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d d' : ℕ}

/-- Converging parameters and scalars give converging vectors in the total space. -/
theorem Framing.tendsto_smul_vector {B : BallFamilyData g n d} (v : Framing B) {α : Type*}
    {l : Filter α} {b : α → BallBase d} {b₀ : BallBase d} {c : α → Fin n → ℂˣ} {c₀ : Fin n → ℂˣ}
    (j : Fin n) (hb : Tendsto b l (𝓝 b₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun k => tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (b k))
        ⟨(B.curve (b k)).mark j, (c k j : ℂ) * v.vector (b k) j⟩) l
      (𝓝 (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b₀)
        ⟨(B.curve b₀).mark j, (c₀ j : ℂ) * v.vector b₀ j⟩)) := by
  have h := tendsto_smul_tangent (M := B.total)
    ((Units.continuous_val.comp (continuous_apply j)).continuousAt.tendsto.comp hc)
    (((v.continuous_vector j).tendsto b₀).comp hb)
  have e : ∀ (b : BallBase d) (a : ℂ),
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j) (a * v.vector b j) :
        Fin (d + 1) → ℂ) =
      a • (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j)
        (v.vector b j) : Fin (d + 1) → ℂ) := fun b a =>
    (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j)).map_smul a
      (v.vector b j)
  simp only [tangentMap, e]
  exact h

/-- **Framed curves with a mark have no automorphisms**, so isomorphisms between two are equal. -/
theorem IsFramedIso.unique (hn : 0 < n) (hg : 2 < 2 * g + n) {X Y : FramedCurve g n}
    {e e' : RiemannSurface.Biholomorph X.curve.carrier Y.curve.carrier}
    (h : IsFramedIso X Y e) (h' : IsFramedIso X Y e') (x : X.curve.carrier) :
    e.toEquiv x = e'.toEquiv x := by
  have hc : e'.toEquiv.symm (e.toEquiv x) = x :=
    eq_id_of_curveDeriv_eq hg X.nodes_eq (h.trans h'.symm).1 ⟨0, hn⟩ (X.vector_ne _)
      ((h.trans h'.symm).2 _) x
  exact (e'.toEquiv.symm_apply_eq).1 hc

variable {B : BallFamilyData g n d} {B' : BallFamilyData g n d'} (v : Framing B) (v' : Framing B')
  {b : ℕ → BallBase d} {b' : ℕ → BallBase d'} {b₀ : BallBase d} {b₀' : BallBase d'}
  {t t' : ℕ → Fin n → ℂˣ} {t₀ t₀' : Fin n → ℂˣ}

/-- **Isomorphisms of framed curves converge** along a subsequence. -/
theorem exists_subseq_tendsToMap_isFramedIso (hb : Tendsto b atTop (𝓝 b₀))
    (hb' : Tendsto b' atTop (𝓝 b₀')) (ht : Tendsto t atTop (𝓝 t₀))
    (ht' : Tendsto t' atTop (𝓝 t₀'))
    (e : ∀ k, RiemannSurface.Biholomorph (B.curve (b k)).carrier (B'.curve (b' k)).carrier)
    (he : ∀ k, IsFramedIso ((v.scale (t k)).framedCurve (b k))
      ((v'.scale (t' k)).framedCurve (b' k)) (e k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ γ : RiemannSurface.Biholomorph (B.curve b₀).carrier (B'.curve b₀').carrier,
        IsFramedIso ((v.scale t₀).framedCurve b₀) ((v'.scale t₀').framedCurve b₀') γ ∧
        TendsToMap B B' atTop (b := b ∘ φ) (b' := b' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv)
          ⇑γ.toEquiv := by
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := B.exists_subseq_tendsToMap B' hb hb' e fun k => (he k).1
  refine ⟨φ, hφ, γ, ⟨hγ, fun j => ?_⟩, hl⟩
  have hbφ := hb.comp hφ.tendsto_atTop
  have hbφ' := hb'.comp hφ.tendsto_atTop
  have h2 := hl.tendsto_curveDeriv (x := fun k => (B.curve (b (φ k))).mark j)
    (v := fun k => (t (φ k) j : ℂ) * v.vector (b (φ k)) j)
    (fun k => (e (φ k)).mdifferentiable_toFun) γ.mdifferentiable_toFun hbφ hbφ'
    (v.tendsto_smul_vector j hbφ (ht.comp hφ.tendsto_atTop))
  have h3 := v'.tendsto_smul_vector j hbφ' (ht'.comp hφ.tendsto_atTop)
  have heq : ∀ k, tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl (b' (φ k)))
      ⟨(e (φ k)).toEquiv ((B.curve (b (φ k))).mark j),
        curveDeriv (e (φ k)).toEquiv ((B.curve (b (φ k))).mark j)
          ((t (φ k) j : ℂ) * v.vector (b (φ k)) j)⟩ =
      tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl (b' (φ k)))
        ⟨(B'.curve (b' (φ k))).mark j, (t' (φ k) j : ℂ) * v'.vector (b' (φ k)) j⟩ := fun k =>
    congrArg _ (Bundle.TotalSpace.ext ((he (φ k)).1.2 j).symm (heq_of_eq ((he (φ k)).2 j)))
  have h4 := eq_of_tendsto_tangent h2 (h3.congr fun k => (heq k).symm)
  have hinj : ∀ p q, p = q → ∀ u w : ℂ, (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl b₀') p u :
      Fin (d' + 1) → ℂ) = mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d' + 1) → ℂ) (B'.incl b₀') q w → u = w := by
    rintro p _ rfl u w h
    exact (B'.isFibre_incl b₀').2.2.1 p h
  exact hinj _ _ (hγ.2 j).symm _ _ h4.2

/-- **Limits of isomorphic framed curves are isomorphic.** -/
theorem smul_classMap_eq_of_tendsto (hb : Tendsto b atTop (𝓝 b₀)) (hb' : Tendsto b' atTop (𝓝 b₀'))
    (ht : Tendsto t atTop (𝓝 t₀)) (ht' : Tendsto t' atTop (𝓝 t₀'))
    (h : ∀ k, t k • v.classMap (b k) = t' k • v'.classMap (b' k)) :
    t₀ • v.classMap b₀ = t₀' • v'.classMap b₀' := by
  choose e he using fun k => FramedModuli.mk_eq_mk_iff.1 (h k)
  obtain ⟨φ, -, γ, hγ, -⟩ := exists_subseq_tendsToMap_isFramedIso v v' hb hb' ht ht' e he
  exact FramedModuli.mk_eq_mk_iff.2 ⟨γ, hγ⟩

/-- With a mark isomorphisms of converging framed curves tend to that of the limits. -/
theorem tendsToMap_of_isFramedIso (hn : 0 < n) (hg : 2 < 2 * g + n) (hb : Tendsto b atTop (𝓝 b₀))
    (hb' : Tendsto b' atTop (𝓝 b₀')) (ht : Tendsto t atTop (𝓝 t₀))
    (ht' : Tendsto t' atTop (𝓝 t₀'))
    (e : ∀ k, RiemannSurface.Biholomorph (B.curve (b k)).carrier (B'.curve (b' k)).carrier)
    (he : ∀ k, IsFramedIso ((v.scale (t k)).framedCurve (b k))
      ((v'.scale (t' k)).framedCurve (b' k)) (e k))
    {γ : RiemannSurface.Biholomorph (B.curve b₀).carrier (B'.curve b₀').carrier}
    (hγ : IsFramedIso ((v.scale t₀).framedCurve b₀) ((v'.scale t₀').framedCurve b₀') γ) :
    TendsToMap B B' atTop (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv := by
  intro x V hV
  have : (𝓝 (B.incl b₀ x)).IsCountablyGenerated := by
    rw [← (chartAt (Fin (d + 1) → ℂ) (B.incl b₀ x)).symm_map_nhds_eq (mem_chart_source _ _)]
    infer_instance
  obtain ⟨N, hN⟩ := (𝓝 (B.incl b₀ x)).exists_antitone_basis
  by_contra hne
  obtain ⟨ψ, hψ, hψ'⟩ := extraction_forall_of_frequently fun m =>
    not_eventually.1 fun hev => hne ⟨N m, hN.mem m, hev⟩
  obtain ⟨φ, hφ, γ', hγ', hl⟩ := exists_subseq_tendsToMap_isFramedIso v v'
    (hb.comp hψ.tendsto_atTop) (hb'.comp hψ.tendsto_atTop) (ht.comp hψ.tendsto_atTop)
    (ht'.comp hψ.tendsto_atTop) (fun k => e (ψ k)) fun k => he (ψ k)
  have hx : γ'.toEquiv x = γ.toEquiv x := hγ'.unique hn hg hγ x
  obtain ⟨S, hS, hev⟩ := hl x V (by rwa [hx])
  obtain ⟨m, hm⟩ := hN.mem_iff.1 hS
  obtain ⟨k, hk, hmk⟩ := (hev.and (hφ.tendsto_atTop.eventually_ge_atTop m)).exists
  exact hψ' (φ k) fun y hy => hk y (hm (hN.antitone hmk hy))

end StableMappingClass.Recon
