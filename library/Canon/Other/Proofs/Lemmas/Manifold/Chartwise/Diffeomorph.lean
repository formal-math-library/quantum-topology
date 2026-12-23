import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.CutShellConnected
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.DualNodes
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.DualThickenings
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.GlueSides
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.MarkedMap
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.Middle
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.TubeDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TransversePair

/-!
# Homeomorphic closed 3-manifolds are diffeomorphic

Two oriented closed connected smooth 3-manifolds related by an orientation-preserving
homeomorphism are related by an orientation-preserving diffeomorphism. The homeomorphism carries
the product between two dual thickened skeleta of a triangulation to one; both contain smooth end
surfaces, the fundamental group of the product gives a marked diffeomorphism of these, and it
extends over both sides, as it carries cut systems that are null on a side to such systems.

## Main results

* `Canon.exists_diffeomorph_of_homeomorph`
* `Canon.nonempty_diffeomorph_of_homeomorph`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

/-- A marking transported along maps into the source and out of the target. -/
theorem exists_conjugate_comp {Z S X Y : Type*} [TopologicalSpace Z] [TopologicalSpace S]
    [TopologicalSpace X] [TopologicalSpace Y] {p p' : C(S, X)} {x : S} (q : Path (p x) (p' x))
    (h : ∀ a : Path x x, ((a.map p.continuous).trans q).Homotopic
      (q.trans (a.map p'.continuous)))
    (k : C(Z, S)) {z : Z} (hz : k z = x) (θ : C(X, Y)) :
    ∃ r : Path (θ.comp (p.comp k) z) (θ.comp (p'.comp k) z),
      ∀ c : Path z z, ((c.map (θ.comp (p.comp k)).continuous).trans r).Homotopic
        (r.trans (c.map (θ.comp (p'.comp k)).continuous)) := by
  subst hz
  refine ⟨q.map θ.continuous, fun c => ?_⟩
  have h1 := (h (c.map k.continuous)).map θ
  rwa [Path.map_trans _ q θ.continuous, Path.map_trans q _ θ.continuous] at h1

variable {M M' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
  [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']

/-- A surface map that is marked in a set below height one carries a cut system null there to one
null below height one on the other side, and so its germ extends over the lower sides. -/
theorem exists_lowerExtension_of_marking {Sig : Type} [TopologicalSpace Sig] [CompactSpace Sig]
    (h : M ≃ₜ M') {f : C(M, ℝ)} {e : Sig × ℝ → M} (hl : IsLevelProduct f e) {H g : M → ℝ}
    {H' g' : M' → ℝ} (hH : IsEndSurface e H) (hg : IsSideFunction f e H g)
    (hH' : IsEndSurface (h ∘ e) H')
    (hg' : IsSideFunction (f.comp (h.symm : C(M', M))) (h ∘ e) H' g')
    (hB : Chartwise.SpheresBoundBalls (f ⁻¹' Iio 1))
    (hB' : Chartwise.SpheresBoundBalls (f.comp (h.symm : C(M', M)) ⁻¹' Iio 1))
    (hne : ∃ x, f x = 1) {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) M'}
    {g₀ : M → ℝ} {g₀' : M' → ℝ} (m : Chartwise.LevelModel o g₀)
    (m' : Chartwise.LevelModel o' g₀') (hz : ∀ x, g₀ x = 0 ↔ g x = 0)
    {ψ : OpenPartialHomeomorph M M'} (hψ : Chartwise.IsSideGerm (-g) (-g') ψ)
    (φ : C(m.surface.carrier, m'.surface.carrier))
    (hψφ : ∀ s, ψ (m.collar (s, 0)) = m'.collar (φ s, 0)) [PathConnectedSpace m.surface.carrier]
    {W : Set M} (hW : W ⊆ f ⁻¹' Iio 1) {p : C(m.surface.carrier, W)}
    {p' : C(m'.surface.carrier, W)} (hp : ∀ s, (p s : M) = m.collar (s, 0))
    (hp' : ∀ s, (p' s : M) = h.symm (m'.collar (s, 0))) {x : m.surface.carrier}
    (q : Path (p x) (p' (φ x)))
    (hmark : ∀ a : Path x x, ((a.map p.continuous).trans q).Homotopic
      (q.trans (a.map (p'.comp φ).continuous)))
    {n : ℕ} {b : Fin n → ℝ × ℝ → m.surface.carrier} (hb : ∀ i, IsAnnularBand (𝓡 2) (b i))
    (hd : Pairwise (Disjoint on fun i => range (b i))) (hc : IsConnected (coreCompl b))
    (hn : homTwoCard m.surface.carrier = 2 ^ (2 * n))
    (hnull : ∀ i, ∃ R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, m.surface.carrier),
      (∀ x, R ⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ = b i (x, 0)) ∧
      ((⟨inclusion hW, continuous_inclusion _⟩ : C(W, f ⁻¹' Iio 1)).comp
        (p.comp R)).Nullhomotopic) :
    ∃ Ψ : OpenPartialHomeomorph M M', ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ Ψ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Ψ.symm Ψ.target ∧ {x | 0 ≤ -(g x)} ⊆ Ψ.source ∧
      Ψ '' {x | 0 ≤ -(g x)} = {x | 0 ≤ -(g' x)} ∧ ∀ᶠ x in 𝓝ˢ {x | g x = 0}, Ψ x = ψ x := by
  obtain ⟨x₁, hx₁⟩ := hne
  refine exists_lowerExtension hl hH hg (hl.map h) hH' hg' hB hB' ⟨x₁, hx₁⟩ ⟨h x₁, ?_⟩ hψ m hz
    hb hd hc hn fun i => ?_
  · change f (h.symm (h x₁)) = 1
    rw [h.symm_apply_apply, hx₁]
  obtain ⟨R, hR, hRn⟩ := hnull i
  set k : C(W, f ⁻¹' Iio 1) := ⟨inclusion hW, continuous_inclusion _⟩
  let η : C(f ⁻¹' Iio 1, f.comp (h.symm : C(M', M)) ⁻¹' Iio 1) :=
    ⟨fun y => ⟨h y, show f (h.symm (h y)) < 1 by rw [h.symm_apply_apply]; exact y.2⟩, by fun_prop⟩
  have hR' := (nullhomotopic_iff_of_conjugate (p' := p'.comp φ) q hmark k R).1 hRn
  refine ⟨k.comp (p.comp R), η.comp (k.comp ((p'.comp φ).comp R)), hRn, hR'.comp_right η,
    fun v => ?_, fun t => ?_⟩
  · change h (p' (φ (R v)) : M) = ψ (p (R v) : M)
    rw [hp, hψφ, hp', h.apply_symm_apply]
  · change (p (R _) : M) = _
    rw [hp, hR]

/-- For a homeomorphism of oriented closed connected smooth 3-manifolds there is a diffeomorphism
which preserves the orientations if the homeomorphism does. -/
theorem exists_diffeomorph_matching (o : ManifoldOrientation (𝓡 3) M)
    (o' : ManifoldOrientation (𝓡 3) M') (h : M ≃ₜ M') :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M',
      IsTopologicallyOrientationPreserving o o' h → IsOrientationPreserving o o' Φ := by
  classical
  obtain ⟨k, K, hK, hM, φK, hs, hs', hhs, hhs'⟩ := exists_subordinate_complex h
  set T := (lowerThickening hK hM).map φK
  set T' := (upperThickening hK hM).map φK
  obtain ⟨e, heo, her, hek, hpath, hχ, hTn⟩ :
      ∃ e : {x // T.height x = 1 / 2} × ℝ → M, IsOpenEmbedding e ∧
        range e = T.height ⁻¹' Ioo 0 1 ∧
        (∃ g : ℝ → ℝ, StrictMono g ∧ ∀ a t, T.height (e (a, t)) = g t) ∧
        IsPathConnected (T.height ⁻¹' {1 / 2}) ∧
        T.edgeCount + T'.nodeCount = T'.edgeCount + T.nodeCount ∧
        T.nodeCount + 1 ≤ T.edgeCount := exists_dualProduct hK hM φK
  have hl : IsLevelProduct T.height e := ⟨heo, T.height_mem, her, hek⟩
  have hlev := hpath.isConnected
  have hT' : ∀ x, T'.height x = 1 - T.height x := fun x =>
    upperThickening_height hK hM (φK.symm x)
  have hheight : T'.height = 1 - T.height := ContinuousMap.ext hT'
  have : CompactSpace {x // T.height x = 1 / 2} := isCompact_iff_compactSpace.1
    (isClosed_eq T.height.continuous continuous_const).isCompact
  have : ConnectedSpace {x // T.height x = 1 / 2} := Subtype.connectedSpace hlev
  have hl' := hl.map h
  have hu := hl.reverse
  have hu' := hl'.reverse
  -- end surfaces in both products, their side functions and models
  obtain ⟨H, hH⟩ := exists_isEndSurface hl.isOpenEmbedding
  obtain ⟨g, hg⟩ := hH.exists_isSideFunction hl
  obtain ⟨H', hH'⟩ := exists_isEndSurface hl'.isOpenEmbedding
  obtain ⟨g', hg'⟩ := hH'.exists_isSideFunction hl'
  obtain ⟨m⟩ := Chartwise.nonempty_levelModel o hg.smooth
    (by simpa [neg_neg] using (neg_neg g ▸ hg.reverse.isRegularSide hu hH.reverse).regular)
  obtain ⟨m'⟩ := Chartwise.nonempty_levelModel o' hg'.smooth
    (by simpa using (neg_neg g' ▸ hg'.reverse.isRegularSide hu' hH'.reverse).regular)
  let ζ : m.surface.carrier ≃ₜ endZeros e H :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (hg.zeros_eq hl))
  let ζ' : m'.surface.carrier ≃ₜ endZeros (h ∘ e) H' :=
    m'.zeroHomeomorph.trans (Homeomorph.setCongr (hg'.zeros_eq hl'))
  have := Subtype.connectedSpace hH.isConnected_zeros
  have := Subtype.connectedSpace hH'.isConnected_zeros
  have : ConnectedSpace m.surface.carrier := ζ.symm.surjective.connectedSpace ζ.symm.continuous
  have : ConnectedSpace m'.surface.carrier :=
    ζ'.symm.surjective.connectedSpace ζ'.symm.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := m.surface.carrier)
  -- the two surfaces mapped to the shell
  have hshell : T'.shell = range e := by
    rw [hl.range_eq, GraphThickening.shell, hheight]
    ext x
    simp only [mem_preimage, mem_Ioo, ContinuousMap.sub_apply, ContinuousMap.one_apply]
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
  let θ : range (h ∘ e) ≃ₜ T'.shell := h.symm.subtype fun y => by
    rw [hl'.range_eq, hshell, hl.range_eq]
    rfl
  let p : C(m.surface.carrier, T'.shell) :=
    ⟨fun s => ⟨ζ s, hshell ▸ (ζ s).2.1⟩, by fun_prop⟩
  let p' : C(m'.surface.carrier, T'.shell) :=
    ⟨fun s => θ ⟨ζ' s, (ζ' s).2.1⟩, by fun_prop⟩
  have hp : ∀ x, Bijective (FundamentalGroup.map p x) := fun x => by
    refine (congrArg Bijective (funext fun z => ?_)).mp
      ((fundamentalGroup_map_bijective_of_homeomorph (Homeomorph.setCongr hshell.symm) _).comp
        ((hH.bijective (ζ x)).comp (fundamentalGroup_map_bijective_of_homeomorph ζ x)))
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  have hp' : ∀ x, Bijective (FundamentalGroup.map p' x) := fun x => by
    refine (congrArg Bijective (funext fun z => ?_)).mp
      ((fundamentalGroup_map_bijective_of_homeomorph θ _).comp
        ((hH'.bijective (ζ' x)).comp (fundamentalGroup_map_bijective_of_homeomorph ζ' x)))
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  -- the marked map of the surfaces and the cut systems
  obtain ⟨E', -, -, hcard', hwalk', -⟩ := T'.exists_offTree (by
    rw [show T'.height ⁻¹' {1 / 2} = T.height ⁻¹' {1 / 2} from ext fun x => by
      simp only [mem_preimage, mem_singleton_iff, hT']
      constructor <;> intro hx <;> linarith]
    exact hlev)
  obtain ⟨E, x₁, -, hcard, -, hloop⟩ := T.exists_offTree hlev
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hconn := GraphThickening.isPathConnected_cutShell (E := E)
    (show IsConnected (T.height ⁻¹' Ioo 0 1) from hl.range_eq ▸
      isConnected_range hl.isOpenEmbedding.continuous)
    fun j hj => ⟨x₁, hloop j hj⟩
  have hEE : E.card = E'.card := by omega
  have hmodel : T'.HasHoleModel (T'.cutShell (E' : Set (Fin T'.edgeCount))) fun e => e.1 ∈ E' :=
    upperThickening.hasHoleModel_cutShell_map φK hcard' hwalk'
  obtain ⟨D⟩ := GraphThickening.nonempty_endModel hmodel hp
    (n := 2 * E'.card - 1) (by omega)
  obtain ⟨D'⟩ := GraphThickening.nonempty_endModel hmodel hp'
    (n := 2 * E'.card - 1) (by omega)
  obtain ⟨hS, hS', b, φ, x, q, hb, hd, hc, hnull, hmark⟩ :=
    D.exists_markedMap hmodel (by omega) p p' hp hp' D'
  let θT : T'.shell ≃ₜ T.shell := Homeomorph.setCongr (hshell.trans hl.range_eq)
  obtain ⟨-, c, hcb, hcd, hcc, hcnull⟩ := GraphThickening.exists_cutSystem hconn
    ((θT : C(_, _)).comp p)
    (fun x => by
      refine (congrArg Bijective (funext fun z => ?_)).mp
        ((fundamentalGroup_map_bijective_of_homeomorph θT _).comp (hp x))
      induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl)
    (hEE ▸ hS.le)
  -- the germ extends over both sides
  obtain ⟨ψ, hψ, -, hψφ⟩ := m.exists_isSideGerm m' φ
  obtain ⟨i⟩ : Nonempty (Fin T.edgeCount) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i'⟩ : Nonempty (Fin T'.edgeCount) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ψ₀, h0, h0', hs0, hi0, he0⟩ := exists_lowerExtension_of_marking h hl hH hg hH' hg'
    (GraphThickening.spheresBoundBalls hs hl) (GraphThickening.spheresBoundBalls hhs hl')
    (let ⟨_, _, _, _, x, _, hx⟩ := hs (T.src i); ⟨x, hx⟩) m m' (fun _ => Iff.rfl) hψ.neg
    (φ : C(m.surface.carrier, m'.surface.carrier)) (fun s => hψφ s 0)
    (W := T'.shell) (fun y hy => ((hshell.trans hl.range_eq).subset hy).2) (fun s => rfl)
    (fun s => rfl) q hmark hcb hcd hcc (hEE ▸ hS) fun j => by
      obtain ⟨R, hR, hRn⟩ := hcnull j
      exact ⟨R, hR, hRn⟩
  obtain ⟨ψ₁, h1, h1', hs1, hi1, he1⟩ := exists_lowerExtension_of_marking h hu hH.reverse
    hg.reverse hH'.reverse hg'.reverse
    (hheight ▸ GraphThickening.spheresBoundBalls hs' (e := endReverse e) (hheight ▸ hu))
    (by
      have := GraphThickening.spheresBoundBalls hhs' (e := endReverse (h ∘ e))
        (show IsLevelProduct (T'.height.comp (h.symm : C(M', M))) _ by rw [hheight]; exact hu')
      rw [show (T'.map h).height = T'.height.comp (h.symm : C(M', M)) from rfl, hheight] at this
      exact this)
    (let ⟨_, _, _, _, x, _, hx⟩ := hs' (T'.src i'); ⟨x, hheight ▸ hx⟩) m m'
    (fun _ => neg_eq_zero.symm) hψ.neg.neg (φ : C(m.surface.carrier, m'.surface.carrier))
    (fun s => hψφ s 0) (W := T'.shell) (fun y hy => hheight ▸ hy.2) (fun s => rfl) (fun s => rfl)
    q hmark hb hd hc hS fun j => by
      obtain ⟨R, hR, hRn⟩ := hnull j
      exact ⟨R, hR, hRn.comp_right
        ⟨inclusion fun y hy => hheight.subst (motive := fun f => f y < 1) hy,
          continuous_inclusion _⟩⟩
  obtain ⟨Φ, hsign, hΦ⟩ := Chartwise.exists_diffeomorph_of_sides hg.smooth.continuous
    hg'.smooth.continuous hψ h0 h0' h1 h1' (by simpa using hs0) (by simpa using hi0)
    (by simpa using hs1) (by simpa using hi1) he0
    (show ∀ᶠ y in 𝓝ˢ {y | g y = 0}, ψ₁ y = ψ y by simpa using he1)
  -- orientation
  obtain ⟨γ, δ, hγδ, hone⟩ := exists_transverse_pair (g := E'.card) (by omega) hS'
  obtain ⟨r, hr⟩ := exists_conjugate_comp
    (p' := p'.comp (φ : C(m.surface.carrier, m'.surface.carrier))) q hmark
    (ζ.symm : C(endZeros e H, m.surface.carrier))
    (ζ.symm_apply_apply x) (θ.symm : C(T'.shell, range (h ∘ e)))
  refine ⟨Φ, fun ho => isOrientationPreserving_of_sides ho Φ hl hH hH' hg hg' m'
    (fun y => (hsign y).1) (fun y => (hsign y).2)
    _ _ (fun y => ?_) (fun y => ?_) r hr γ δ hγδ hone⟩
  · change h (ζ (ζ.symm y) : M) = h y
    rw [ζ.apply_symm_apply]
  · change h (h.symm (ζ' (φ (ζ.symm y)) : M')) = Φ y
    rw [h.apply_symm_apply, hΦ y ((hg.zeros_eq hl).superset y.2)]
    conv_rhs => rw [← ζ.apply_symm_apply y]
    exact (hψφ _ 0).symm

/-- Oriented closed connected smooth 3-manifolds with an orientation-preserving homeomorphism
have an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_of_homeomorph (o : ManifoldOrientation (𝓡 3) M)
    (o' : ManifoldOrientation (𝓡 3) M') (h : M ≃ₜ M')
    (ho : IsTopologicallyOrientationPreserving o o' h) :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', IsOrientationPreserving o o' Φ :=
  (exists_diffeomorph_matching o o' h).imp fun _ hΦ => hΦ ho

/-- Homeomorphic closed connected orientable smooth 3-manifolds are diffeomorphic. -/
theorem nonempty_diffeomorph_of_homeomorph (o : ManifoldOrientation (𝓡 3) M)
    (o' : ManifoldOrientation (𝓡 3) M') (h : M ≃ₜ M') : Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') :=
  ⟨(exists_diffeomorph_matching o o' h).choose⟩

end Canon
