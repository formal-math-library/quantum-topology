/-
The class of discs close to a bubble tree is the sum of the classes of its components.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.Cut
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.Pinch
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.SphereReparametrise
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.TreeNecks

/-!
# Homology in a Gromov limit

If discs converge to rooted data on the components less their nodes, the changes of parameters
collapse towards the parents and the necks have small images, then eventually the class of a disc
relative to `L` is the sum of the classes of the components.  The necks are pinched to the values
at the nodes, the disc is cut there, and each piece, read in the parameters of its component, is
near to that component.

## Main result

* `Symplectic.GromovCompactness.RootedData.eventually_discClass_eq_homologyClass`: the
  additivity.
-/

open Filter Topology Set Metric OnePoint JHolomorphic AlgebraicTopology
open scoped unitInterval

noncomputable section

universe u

namespace Symplectic.GromovCompactness

variable {M : Type u} [TopologicalSpace M] {L : Set M} {V : Set (M × M)} {Γ : M × M → I → M}

/-- **A tube.**  Near `p` the paths towards `p` stay near every point near `p`. -/
theorem exists_tube (hVo : IsOpen V) (hdiag : ∀ x, (x, x) ∈ V)
    (hΓ : ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ))
    (hΓd : ∀ x t, Γ (x, x) t = x) (p : M) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ ∀ m' ∈ W, ∀ m ∈ W,
      (m', p) ∈ V ∧ (m, p) ∈ V ∧ ∀ t, (m', Γ (m, p) t) ∈ V := by
  have hev : ∀ᶠ x : M × M in 𝓝 (p, p), ∀ t ∈ (univ : Set I), (x.1, Γ (x.2, p) t) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    have hat : ContinuousAt (fun q : (M × M) × I => Γ q.1 q.2) ((p, p), t) :=
      hΓ.continuousAt (prod_mem_nhds (hVo.mem_nhds (hdiag p)) univ_mem)
    have h2 : ContinuousAt (fun z : (M × M) × I => (z.1.1, Γ (z.1.2, p) z.2)) ((p, p), t) :=
      (continuous_fst.comp continuous_fst).continuousAt.prodMk
        (hat.comp_of_eq (((continuous_snd.comp continuous_fst).prodMk continuous_const).prodMk
          continuous_snd).continuousAt rfl)
    exact h2.eventually_mem (hVo.mem_nhds (by simpa [hΓd] using hdiag p))
  have hV' : ∀ᶠ m : M in 𝓝 p, (m, p) ∈ V :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually_mem (hVo.mem_nhds (hdiag p))
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU₁ hU₂) hV')
  exact ⟨W, hWo, hpW, fun m' hm' m hm => ⟨(hW hm').2, (hW hm).2,
    fun t => hU (show (m', m) ∈ U₁ ×ˢ U₂ from ⟨(hW hm').1.1, (hW hm).1.2⟩) t trivial⟩⟩

namespace RootedData

variable (D : RootedData M)

attribute [local instance] RootedData.fintype

/-- The domain of a component: the closed disc or the sphere. -/
def domAt (v : D.vertex) : Set (OnePoint ℂ) := {x | D.isDisc v → x ∈ closedDisc}

open Classical in
/-- The value at the node towards the parent, at the root that at `1`. -/
def nodeValue (v : D.vertex) : M :=
  if v = D.root then D.comp v ((1 : ℂ) : OnePoint ℂ) else D.comp v (D.up v)

omit [TopologicalSpace M] in
/-- The domains are closed. -/
theorem isClosed_domAt (v : D.vertex) : IsClosed (D.domAt v) := by
  by_cases h : D.isDisc v
  · have : D.domAt v = closedDisc := by ext; simp [domAt, h]
    rw [this]
    exact ((isCompact_closedBall _ _).image continuous_coe).isClosed
  · have : D.domAt v = univ := by ext; simp [domAt, h]
    rw [this]
    exact isClosed_univ

omit [TopologicalSpace M] in
/-- The upper node is in the domain. -/
theorem up_mem_domAt {v : D.vertex} (hv : v ≠ D.root) : D.up v ∈ D.domAt v := fun hd => by
  obtain ⟨z, hz, he⟩ := D.up_disc v hv hd
  rw [he, coe_mem_closedDisc, hz]

omit [TopologicalSpace M] in
/-- The lower node is in the domain of the parent. -/
theorem down_mem_domAt {v : D.vertex} (hv : v ≠ D.root) : D.down v ∈ D.domAt (D.parent v) :=
  fun hp => by
    by_cases hd : D.isDisc v
    · obtain ⟨z, hz, he⟩ := D.down_disc v hv hd
      rw [he, coe_mem_closedDisc, hz]
    · obtain ⟨z, hz, he⟩ := D.down_sphere v hv hd hp
      rw [he, coe_mem_closedDisc]
      exact hz.le

variable {D}

/-- A component is continuous on its domain. -/
theorem continuousOn_comp
    (hd : ∀ v, D.isDisc v → ContinuousOn (fun z : ℂ => D.comp v z) (closedBall 0 1))
    (hs : ∀ v, ¬D.isDisc v → Continuous (D.comp v)) (v : D.vertex) :
    ContinuousOn (D.comp v) (D.domAt v) := by
  by_cases h : D.isDisc v
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := hx h
    rw [show D.domAt v = OnePoint.some '' closedBall 0 1 by ext; simp [domAt, h, closedDisc],
      ContinuousWithinAt, ← isOpenEmbedding_coe.map_nhdsWithin_eq, tendsto_map'_iff]
    exact hd v h z hz
  · exact (hs v h).continuousOn

omit [TopologicalSpace M] in
/-- The value at the node of a disc is in `L`. -/
theorem nodeValue_mem (hdb : ∀ v, D.isDisc v → MapsTo (fun z : ℂ => D.comp v z) (sphere 0 1) L)
    {v : D.vertex} (hv : D.isDisc v) : D.nodeValue v ∈ L := by
  rw [nodeValue]
  split_ifs with h
  · exact hdb v hv (by simp)
  · obtain ⟨z, hz, he⟩ := D.up_disc v h hv
    rw [he]
    exact hdb v hv (mem_sphere_zero_iff_norm.2 hz)

omit [TopologicalSpace M] in
/-- The value at the node seen from the parent. -/
theorem nodeValue_eq {v : D.vertex} (hv : v ≠ D.root) :
    D.comp (D.parent v) (D.down v) = D.nodeValue v := by
  rw [nodeValue, if_neg hv, D.comp_up v hv]

/-- Small radii: disjoint balls, spheres inside, and values near those at the nodes. -/
theorem eventually_radius (hd : ∀ v, D.isDisc v → ContinuousOn (fun z : ℂ => D.comp v z) (closedBall 0 1))
    (hs : ∀ v, ¬D.isDisc v → Continuous (D.comp v)) {W : D.vertex → Set M}
    (hW : ∀ c, IsOpen (W c) ∧ D.nodeValue c ∈ W c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c, c ≠ D.root →
      (∀ x ∈ nodeBall (D.up c) ε, x ∈ D.domAt c → D.comp c x ∈ W c) ∧
      (∀ x ∈ nodeBall (D.down c) ε, x ∈ D.domAt (D.parent c) → D.comp (D.parent c) x ∈ W c) ∧
      (D.parent c ≠ D.root →
        Disjoint (nodeBall (D.down c) ε) (nodeBall (D.up (D.parent c)) ε)) ∧
      (∀ a, a ≠ D.root → a ≠ c → D.parent a = D.parent c →
        Disjoint (nodeBall (D.down a) ε) (nodeBall (D.down c) ε)) ∧
      (¬D.isDisc c → D.isDisc (D.parent c) →
        nodeBall (D.down c) ε ⊆ OnePoint.some '' ball (0 : ℂ) 1) := by
  have hsub : ∀ {x : OnePoint ℂ} {U : Set (OnePoint ℂ)}, U ∈ 𝓝 x →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, nodeBall x ε ⊆ U := fun {x U} hU => by
    obtain ⟨ε, hε, h⟩ := exists_nodeBall_subset x hU
    exact eventually_of_mem (Ioc_mem_nhdsGT hε) h
  have hdisj : ∀ {x y : OnePoint ℂ}, x ≠ y →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, Disjoint (nodeBall x ε) (nodeBall y ε) := fun {x y} hxy => by
    obtain ⟨U, U', hU, hU', hxU, hyU, h⟩ := t2_separation hxy
    filter_upwards [hsub (hU.mem_nhds hxU), hsub (hU'.mem_nhds hyU)] with ε h₁ h₂
    exact h.mono h₁ h₂
  have hval : ∀ {v c : D.vertex} {x : OnePoint ℂ}, x ∈ D.domAt v → D.comp v x = D.nodeValue c →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ nodeBall x ε, y ∈ D.domAt v → D.comp v y ∈ W c :=
    fun {v c x} hx he => by
      have h := eventually_nhdsWithin_iff.1 ((continuousOn_comp hd hs v x hx).eventually_mem
        ((hW c).1.mem_nhds (he ▸ (hW c).2)))
      exact (hsub h).mono fun ε hε y hy => hε hy
  refine eventually_all.2 fun c => ?_
  rcases eq_or_ne c D.root with hc | hc
  · exact Eventually.of_forall fun _ h => absurd hc h
  have h1 := hval (c := c) (D.up_mem_domAt hc) (by rw [nodeValue, if_neg hc])
  have h2 := hval (c := c) (D.down_mem_domAt hc) (nodeValue_eq hc)
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, D.parent c ≠ D.root →
      Disjoint (nodeBall (D.down c) ε) (nodeBall (D.up (D.parent c)) ε) := by
    by_cases hp : D.parent c = D.root
    · exact Eventually.of_forall fun _ h => absurd hp h
    · exact (hdisj (D.down_ne_up c hc hp)).mono fun _ h _ => h
  have h4 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a, a ≠ D.root → a ≠ c → D.parent a = D.parent c →
      Disjoint (nodeBall (D.down a) ε) (nodeBall (D.down c) ε) := by
    refine eventually_all.2 fun a => ?_
    by_cases h : a ≠ D.root ∧ a ≠ c ∧ D.parent a = D.parent c
    · exact (hdisj fun he => h.2.1 (D.down_inj a c h.1 hc h.2.2 he)).mono fun _ h _ _ _ => h
    · exact Eventually.of_forall fun _ ha hne hp => absurd ⟨ha, hne, hp⟩ h
  have h5 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ¬D.isDisc c → D.isDisc (D.parent c) →
      nodeBall (D.down c) ε ⊆ OnePoint.some '' ball (0 : ℂ) 1 := by
    by_cases h : ¬D.isDisc c ∧ D.isDisc (D.parent c)
    · obtain ⟨z, hz, he⟩ := D.down_sphere c hc h.1 h.2
      exact (hsub ((isOpenMap_coe _ isOpen_ball).mem_nhds
        (he ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 hz)))).mono fun _ h _ _ => h
    · exact Eventually.of_forall fun _ h₁ h₂ => absurd ⟨h₁, h₂⟩ h
  filter_upwards [h1, h2, h3, h4, h5] with ε e1 e2 e3 e4 e5 _
  exact ⟨e1, e2, e3, e4, e5⟩

/-- Away from the balls about its nodes the curves are eventually near a component, and there a
sphere's parameters lead into the disc. -/
theorem eventually_near {u : ℕ → ℂ → M} {ψ : D.vertex → ℕ → GL (Fin 2) ℂ}
    (hVo : IsOpen V) (hdiag : ∀ x, (x, x) ∈ V)
    (hd : ∀ v, D.isDisc v → ContinuousOn (fun z : ℂ => D.comp v z) (closedBall 0 1))
    (hs : ∀ v, ¬D.isDisc v → Continuous (D.comp v))
    (hconv : ∀ v, ∀ x ∈ D.domAt v, x ∉ D.nodeSet v →
      Tendsto (fun q : ℕ × OnePoint ℂ => reparametrise (u q.1) (ψ v q.1) q.2)
        (atTop ×ˢ 𝓝[D.domAt v] x) (𝓝 (D.comp v x))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ v, ∀ x ∈ D.domAt v, (v ≠ D.root → x ∉ nodeBall (D.up v) ε) →
      (∀ c, c ≠ D.root → D.parent c = v → x ∉ nodeBall (D.down c) ε) →
        (D.comp v x, reparametrise (u n) (ψ v n) x) ∈ V := by
  refine eventually_all.2 fun v => ?_
  set P := {x | x ∈ D.domAt v ∧ (v ≠ D.root → x ∉ nodeBall (D.up v) ε) ∧
    ∀ c, c ≠ D.root → D.parent c = v → x ∉ nodeBall (D.down c) ε}
  have hP : IsCompact P := by
    have h : P = D.domAt v ∩ (({x | v ≠ D.root → x ∉ nodeBall (D.up v) ε}) ∩
        ⋂ c, {x | c ≠ D.root → D.parent c = v → x ∉ nodeBall (D.down c) ε}) := by
      ext x; simp only [P, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine IsClosed.isCompact (h ▸ (D.isClosed_domAt v).inter (IsClosed.inter ?_
      (isClosed_iInter fun c => ?_)))
    · by_cases hv : v = D.root
      · simp [hv]
      · simpa [hv, compl_def] using (isOpen_nodeBall (D.up v) ε).isClosed_compl
    · by_cases hc : c ≠ D.root ∧ D.parent c = v
      · simpa [hc.1, hc.2, compl_def] using (isOpen_nodeBall (D.down c) ε).isClosed_compl
      · have : {x : OnePoint ℂ | c ≠ D.root → D.parent c = v → x ∉ nodeBall (D.down c) ε} = univ :=
          eq_univ_of_forall fun x h₁ h₂ => absurd ⟨h₁, h₂⟩ hc
        rw [this]
        exact isClosed_univ
  have hmem : {q : ℕ × OnePoint ℂ | q.2 ∈ D.domAt v →
      (D.comp v q.2, reparametrise (u q.1) (ψ v q.1) q.2) ∈ V} ∈ atTop ×ˢ 𝓝ˢ P := by
    refine hP.mem_prod_nhdsSet_of_forall fun x hx => ?_
    have hx' : x ∉ D.nodeSet v := by
      rintro (⟨hv, rfl⟩ | ⟨c, hc, hcv, rfl⟩)
      · exact hx.2.1 hv (mem_nodeBall_self _ hε)
      · exact hx.2.2 c hc hcv (mem_nodeBall_self _ hε)
    have h := (((continuousOn_comp hd hs v x hx.1).tendsto.comp tendsto_snd).prodMk_nhds
      (hconv v x hx.1 hx')).eventually_mem (hVo.mem_nhds (hdiag _))
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h
    exact eventually_prod_iff.2 ⟨pa, hpa, fun y => y ∈ D.domAt v → pb y,
      eventually_nhdsWithin_iff.1 hpb, fun ha _ hb hy => hab ha (hb hy)⟩
  exact (Eventually.curry (p := fun q : ℕ × OnePoint ℂ => q.2 ∈ D.domAt v →
    (D.comp v q.2, reparametrise (u q.1) (ψ v q.1) q.2) ∈ V) hmem).mono
    fun n hn x hx h₁ h₂ => hn.self_of_nhdsSet x (show x ∈ P from ⟨hx, h₁, h₂⟩) hx

open Classical in
/-- **The class of one disc** near the data is the sum of the classes of the components. -/
theorem IsSeparated.discClass_eq 
    (hΓ : ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ))
    (h0 : ∀ p, Γ p 0 = p.1) (h1 : ∀ p, Γ p 1 = p.2)
    (hΓL : ∀ p ∈ V, p.1 ∈ L → p.2 ∈ L → ∀ t, Γ p t ∈ L)
    (hd : ∀ v, D.isDisc v → ContinuousOn (fun z : ℂ => D.comp v z) (closedBall 0 1))
    (hdb : ∀ v, D.isDisc v → MapsTo (fun z : ℂ => D.comp v z) (sphere 0 1) L)
    (hs : ∀ v, ¬D.isDisc v → Continuous (D.comp v))
    {g : D.vertex → GL (Fin 2) ℂ} {ε : ℝ} (h : D.IsSeparated g ε) {u : ℂ → M}
    (hu : ContinuousOn u (closedBall 0 1)) (hub : MapsTo u (sphere 0 1) L)
    {W : D.vertex → Set M}
    (htube : ∀ c, ∀ m' ∈ W c, ∀ m ∈ W c, (m', D.nodeValue c) ∈ V ∧ (m, D.nodeValue c) ∈ V ∧
      ∀ t, (m', Γ (m, D.nodeValue c) t) ∈ V)
    (hup : ∀ c, c ≠ D.root → ∀ x ∈ nodeBall (D.up c) ε, x ∈ D.domAt c → D.comp c x ∈ W c)
    (hdown : ∀ c, c ≠ D.root → ∀ x ∈ nodeBall (D.down c) ε, x ∈ D.domAt (D.parent c) →
      D.comp (D.parent c) x ∈ W c)
    (hneck : ∀ c, c ≠ D.root → ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ D.downSet g ε c →
      z ∉ D.upCompl g ε c → u z ∈ W c)
    (hfar : ∀ v, ∀ x ∈ D.domAt v, (v ≠ D.root → x ∉ nodeBall (D.up v) ε) →
      (∀ c, c ≠ D.root → D.parent c = v → x ∉ nodeBall (D.down c) ε) →
        (D.comp v x, reparametrise u (g v) x) ∈ V) :
    discClass L u = ∑ v, D.classAt L v := by
  obtain ⟨K, N, F, hK, hN, hF, hnest⟩ := h.exists_nested
  set S : Finset D.vertex := Finset.univ.filter (· ≠ D.root)
  have hS : ∀ {c}, c ∈ S ↔ c ≠ D.root := fun {c} => by simp [S]
  have hcont : ∀ A : GL (Fin 2) ℂ, Continuous fun z : ℂ => A • (z : OnePoint ℂ) := fun A =>
    (continuous_gl_smul A).comp continuous_coe
  have hcirc : ∀ c, c ≠ D.root → ∀ z ∈ sphere (0 : ℂ) 1, z ∈ D.downSet g ε c →
      D.nodeValue c ∈ L := fun c _ z hz hzc => nodeValue_mem hdb <| by_contra fun hcd =>
    (h.norm_lt_one hcd hzc).ne (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨w, hw, hwb, hclass, hoff, hon, hval⟩ := exists_pinched hΓ h0 h1 hΓL hu hub S
    (p := D.nodeValue) (T := fun c => D.downSet g ε c \ D.upCompl g ε c) (F := F)
    (fun c _ => ((isOpen_nodeBall _ ε).preimage (hcont _)).sdiff
      ((isOpen_nodeBall _ ε).preimage (hcont _)).isClosed_compl)
    (fun c _ => hF c) (fun c hc => (hnest c (hS.1 hc)).2.2.2.1)
    (fun a ha c hc hac => disjoint_left.2 fun z hza hzc =>
      hzc.2 (h.disjoint_neck (hS.1 ha) (hS.1 hc) hac hza.1 hza.2 hzc.1))
    (fun c hc z hz hzT => by
      have hm := hneck c (hS.1 hc) z hz hzT.1 hzT.2
      exact (htube c _ hm _ hm).1)
    fun c hc z hz hzT => hcirc c (hS.1 hc) z hz hzT.1
  have hKN : ∀ c, c ≠ D.root → K c ⊆ N c := fun c hc => (hnest c hc).2.1
  have hNd : ∀ c, c ≠ D.root → N c ⊆ D.downSet g ε c := fun c hc => (hnest c hc).2.2.1
  obtain ⟨hsum, hpiece⟩ := discClass_eq_sum_cappedClass (L := L) (r := D.nodeValue) (K := K)
    (N := N) D.isRootedBy hK hN hKN
    (fun a c ha hc hne hp => (h.disjoint_downSet ha hc hne hp).mono (hNd a ha) (hNd c hc))
    (fun c hc hp => ((hNd c hc).trans (h.downSet_subset hc hp)).trans (hnest _ hp).1)
    hw hwb (nodeValue_mem hdb D.isDisc_root)
    (fun c hc z _ hzN hzK => hval c (hS.2 hc) z ((hnest c hc).2.2.2.2 ⟨hzN, hzK⟩))
    fun c hc z hz hzN => hcirc c hc z hz (hNd c hc hzN)
  rw [← hclass, hsum]
  refine Finset.sum_congr rfl fun v _ => ?_
  set P := treePiece D.parent D.root K N D.nodeValue w v with hPdef
  have hPoff : ∀ z, v ≠ D.root → z ∉ N v → P z = D.nodeValue v := fun z hv hz => by
    rw [hPdef, treePiece, capOff_of_notMem, if_neg hv, piecewise_eq_of_notMem _ _ _ hz]
    intro c hc hzc
    obtain ⟨hcr, rfl⟩ := mem_childFinset.1 hc
    exact hz (hKN _ hv ((hnest _ hv).1 (h.downSet_subset hcr hv (hNd c hcr (hKN c hcr hzc)))))
  have hPchild : ∀ z c, c ≠ D.root → D.parent c = v → z ∈ K c → P z = D.nodeValue c :=
    fun z c hc hcv hz => by
      rw [hPdef, treePiece, capOff_of_mem (fun a ha b hb hab => ?_) (mem_childFinset.2 ⟨hc, hcv⟩) hz]
      obtain ⟨ha, hav⟩ := mem_childFinset.1 ha
      obtain ⟨hb, hbv⟩ := mem_childFinset.1 hb
      exact (h.disjoint_downSet ha hb hab (hav.trans hbv.symm)).mono
        ((hKN a ha).trans (hNd a ha)) ((hKN b hb).trans (hNd b hb))
  have hPw : ∀ z, (v ≠ D.root → z ∈ N v) →
      (∀ c, c ≠ D.root → D.parent c = v → z ∉ K c) → P z = w z := fun z hz hzc => by
    rw [hPdef, treePiece, capOff_of_notMem fun c hc =>
      hzc c (mem_childFinset.1 hc).1 (mem_childFinset.1 hc).2]
    split_ifs with hv
    · rfl
    · exact piecewise_eq_of_mem _ _ _ (hz hv)
  -- the piece in the parameters of the component is near to the component
  have hclose : ∀ x ∈ D.domAt v, (D.comp v x,
      if g v • x ∈ closedDisc then reparametrise P (g v) x else D.nodeValue v) ∈ V := by
    intro x hx
    have hsphere : g v • x ∉ closedDisc → v ≠ D.root ∧ x ∈ nodeBall (D.up v) ε := fun hout => by
      have hnd : ¬D.isDisc v := fun hd' =>
        hout ((isDiscAutomorphism_iff.1 (h.isAut v hd') x).2 (hx hd'))
      refine ⟨fun e => hnd (e ▸ D.isDisc_root), by_contra fun hb => hout ?_⟩
      obtain ⟨a, ha, he⟩ := h.smul_mem_openDisc hnd hb
      exact he ▸ coe_mem_closedDisc.2 (mem_ball_zero_iff.1 ha).le
    split_ifs with hin
    swap
    · obtain ⟨hv, hball⟩ := hsphere hin
      exact (htube v _ (hup v hv x hball hx) _ (hup v hv x hball hx)).1
    obtain ⟨z, hz, hzx⟩ := hin
    have hback : (g v)⁻¹ • (z : OnePoint ℂ) = x := by rw [hzx, inv_smul_smul]
    rw [show reparametrise P (g v) x = P z by rw [reparametrise, ← hzx]; rfl]
    by_cases hball : v ≠ D.root ∧ x ∈ nodeBall (D.up v) ε
    · obtain ⟨hv, hball⟩ := hball
      have hzC : z ∉ D.upCompl g ε v := fun hc => hc (by rwa [hback])
      have hm' := hup v hv x hball hx
      by_cases hzN : z ∈ N v
      · have hm := hneck v hv z hz (hNd v hv hzN) hzC
        rw [hPw z (fun _ => hzN) fun c hc hcv hzc =>
          hzC (hcv ▸ h.downSet_subset hc (hcv ▸ hv) (hNd c hc (hKN c hc hzc)))]
        obtain ⟨t, ht⟩ := hon v (hS.2 hv) z ⟨hNd v hv hzN, hzC⟩
        rw [ht]
        exact (htube v _ hm' _ hm).2.2 t
      · rw [hPoff z hv hzN]
        exact (htube v _ hm' _ hm').1
    have hzv : v ≠ D.root → z ∈ D.upCompl g ε v := fun hv hc => hball ⟨hv, hback ▸ hc⟩
    have hzN : v ≠ D.root → z ∈ N v := fun hv => hKN v hv ((hnest v hv).1 (hzv hv))
    by_cases hchild : ∃ c, c ≠ D.root ∧ D.parent c = v ∧ x ∈ nodeBall (D.down c) ε
    · obtain ⟨c, hc, hcv, hxc⟩ := hchild
      subst hcv
      have hzc : z ∈ D.downSet g ε c := by simpa [downSet, hback] using hxc
      have hm' := hdown c hc x hxc hx
      by_cases hzK : z ∈ K c
      · rw [hPchild z c hc rfl hzK]
        exact (htube c _ hm' _ hm').1
      · have hzC : z ∉ D.upCompl g ε c := fun h' => hzK ((hnest c hc).1 h')
        rw [hPw z hzN fun a ha hav hza => by
          rcases eq_or_ne a c with rfl | hne
          · exact hzK hza
          · exact disjoint_left.1 (h.disjoint_downSet ha hc hne hav)
              (hNd a ha (hKN a ha hza)) hzc]
        obtain ⟨t, ht⟩ := hon c (hS.2 hc) z ⟨hzc, hzC⟩
        rw [ht]
        exact (htube c _ hm' _ (hneck c hc z hz hzc hzC)).2.2 t
    have hzch : ∀ c, c ≠ D.root → D.parent c = v → z ∉ D.downSet g ε c := fun c hc hcv hzc =>
      hchild ⟨c, hc, hcv, by simpa [downSet, hcv, hback] using hzc⟩
    rw [hPw z hzN fun c hc hcv hzc => hzch c hc hcv (hNd c hc (hKN c hc hzc)),
      hoff z fun e he hze => hze.2 (h.mem_upCompl_of_mem_downSet (hS.1 he)
        ((eq_or_ne v D.root).imp_right hzv) hzch hze.1)]
    have := hfar v x hx (fun hv hb => hball ⟨hv, hb⟩) fun c hc hcv hxc => hchild ⟨c, hc, hcv, hxc⟩
    rwa [show reparametrise u (g v) x = u z by rw [reparametrise, ← hzx]; rfl] at this
  by_cases hv : D.isDisc v
  · have hrep := h.isAut v hv
    have hPb : MapsTo P (sphere 0 1) L := fun z hz =>
      ((hpiece v).2 z hz).elim And.left fun he => mem_of_eq_of_mem he (nodeValue_mem hdb hv)
    rw [classAt, if_pos hv, cappedClass_eq_discClass (nodeValue_mem hdb hv) (hpiece v).1 hPb,
      ← discClass_reparametrise hrep (hpiece v).1 hPb]
    refine (discClass_eq_of_connectingMap hΓ h0 h1 hΓL (hd v hv) (hdb v hv)
      (continuousOn_reparametrise hrep (hpiece v).1) (mapsTo_reparametrise_sphere hrep hPb)
      fun z hz => ?_).symm
    have hzd : (z : OnePoint ℂ) ∈ closedDisc :=
      coe_mem_closedDisc.2 (mem_closedBall_zero_iff.1 hz)
    simpa only [if_pos ((isDiscAutomorphism_iff.1 hrep _).2 hzd)] using hclose _ fun _ => hzd
  · have hvr : v ≠ D.root := fun e => hv (e ▸ D.isDisc_root)
    have hKball : K v ⊆ ball (0 : ℂ) 1 := fun z hz =>
      mem_ball_zero_iff.2 (h.norm_lt_one hv (hNd v hvr (hKN v hvr hz)))
    have hPconst : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ K v → P z = D.nodeValue v := fun z hz hzK => by
      by_cases hzN : z ∈ N v
      · rw [hPw z (fun _ => hzN) fun c hc hcv hzc => hzK ((hnest v hvr).1
          (hcv ▸ h.downSet_subset hc (hcv ▸ hvr) (hNd c hc (hKN c hc hzc))))]
        exact hval v (hS.2 hvr) z ((hnest v hvr).2.2.2.2 ⟨hzN, hzK⟩)
      · exact hPoff z hvr hzN
    set T : OnePoint ℂ → M := fun y =>
      if y ∈ closedDisc then P (y.elim 0 id) else D.nodeValue v
    have hTin : ∀ z : ℂ, ‖z‖ ≤ 1 → T z = P z := fun z hz => if_pos (coe_mem_closedDisc.2 hz)
    have hTcont : Continuous T := by
      have hKc : IsCompact (K v) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hK v)
        (hKball.trans ball_subset_closedBall)
      rw [← continuousOn_univ]
      refine continuousOn_of_cover (isOpenMap_coe (ball (0 : ℂ) 1) isOpen_ball)
        (hKc.image continuous_coe).isClosed.isOpen_compl (fun y _ => ?_)
        (g₀ := T) (g₁ := fun _ => D.nodeValue v) ?_ continuousOn_const (fun _ _ => rfl)
        (fun y hy => ?_)
      · refine (Classical.em (y ∈ OnePoint.some '' K v)).elim (fun h' => Or.inl ?_) Or.inr
        exact image_mono hKball h'
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := hy.2
        refine (ContinuousAt.continuousWithinAt ?_)
        rw [← isOpenEmbedding_coe.continuousAt_iff]
        exact (((hpiece v).1.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz)
          ball_subset_closedBall))).congr (eventually_of_mem (isOpen_ball.mem_nhds hz)
            fun a ha => (hTin a (mem_ball_zero_iff.1 ha).le).symm)
      · simp only [T]
        split_ifs with hy'
        · obtain ⟨z, hz, rfl⟩ := hy'
          exact hPconst z hz fun h' => hy.2 ⟨z, h', rfl⟩
        · rfl
    have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → T z = D.nodeValue v := fun z hz => by
      simp only [T]
      split_ifs with hz'
      · exact hPconst z (mem_closedBall_zero_iff.2 (coe_mem_closedDisc.1 hz'))
          fun h' => ((mem_ball_zero_iff.1 (hKball h')).trans_le hz).false
      · rfl
    rw [classAt, if_neg hv, ← cappedClass_congr (hpiece v).1
      (fun z hz => hTin z (mem_closedBall_zero_iff.1 hz)),
      cappedClass_eq_sphereClass hTcont hout (if_neg infty_notMem_closedDisc)]
    refine congrArg _ ?_
    have hpair : ∀ y, (D.comp v y, T (g v • y)) ∈ V := fun y => hclose y fun h' => absurd h' hv
    have hH : Continuous fun y : I × OnePoint ℂ =>
        Γ (D.comp v y.2, T (g v • y.2)) y.1 :=
      hΓ.comp_continuous ((((hs v hv).comp continuous_snd).prodMk
        (hTcont.comp ((continuous_gl_smul (g v)).comp continuous_snd))).prodMk continuous_fst)
        fun y => ⟨hpair y.2, mem_univ _⟩
    have := sphereClass_eq_of_homotopy (H := fun s y => Γ (D.comp v y, T (g v • y)) s) hH
    simp only [h0, h1] at this
    rw [← sphereClass_comp_smul hTcont (g v), ← this]

/-- **Additivity of the class in a Gromov limit.** -/
theorem eventually_discClass_eq_homologyClass (hVo : IsOpen V) (hdiag : ∀ x, (x, x) ∈ V)
    (hΓ : ContinuousOn (fun p : (M × M) × I => Γ p.1 p.2) (V ×ˢ univ))
    (h0 : ∀ p, Γ p 0 = p.1) (h1 : ∀ p, Γ p 1 = p.2) (hΓd : ∀ x t, Γ (x, x) t = x)
    (hΓL : ∀ p ∈ V, p.1 ∈ L → p.2 ∈ L → ∀ t, Γ p t ∈ L)
    (hd : ∀ v, D.isDisc v → ContinuousOn (fun z : ℂ => D.comp v z) (closedBall 0 1))
    (hdb : ∀ v, D.isDisc v → MapsTo (fun z : ℂ => D.comp v z) (sphere 0 1) L)
    (hs : ∀ v, ¬D.isDisc v → Continuous (D.comp v)) {u : ℕ → ℂ → M}
    (hu : ∀ n, ContinuousOn (u n) (closedBall 0 1) ∧ MapsTo (u n) (sphere 0 1) L)
    {ψ : D.vertex → ℕ → GL (Fin 2) ℂ} (hauto : ∀ v, D.isDisc v → ∀ n, IsDiscAutomorphism (ψ v n))
    (hconv : ∀ v, ∀ x ∈ D.domAt v, x ∉ D.nodeSet v →
      Tendsto (fun q : ℕ × OnePoint ℂ => reparametrise (u q.1) (ψ v q.1) q.2)
        (atTop ×ˢ 𝓝[D.domAt v] x) (𝓝 (D.comp v x)))
    (hcollapse : ∀ c, c ≠ D.root →
      CollapsesTo (fun n => (ψ (D.parent c) n)⁻¹ * ψ c n) atTop (D.up c) (D.down c))
    (hneck : ∀ c, c ≠ D.root → ∀ U ∈ 𝓝 (D.comp c (D.up c)), ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ closedBall (0 : ℂ) 1, (ψ (D.parent c) n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.down c) ε →
        (ψ c n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall (D.up c) ε → u n z ∈ U) :
    ∀ᶠ n in atTop, discClass L (u n) = D.toNodalDisc.homologyClass L := by
  choose W hWo hWp htube using fun c => exists_tube hVo hdiag hΓ hΓd (D.nodeValue c)
  have hε₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c, c ≠ D.root → ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) 1,
      z ∈ D.downSet (ψ · n) ε c → z ∉ D.upCompl (ψ · n) ε c → u n z ∈ W c := by
    refine eventually_all.2 fun c => ?_
    rcases eq_or_ne c D.root with hc | hc
    · exact Eventually.of_forall fun _ h => absurd hc h
    obtain ⟨ε₁, hε₁, hn⟩ := hneck c hc (W c)
      ((hWo c).mem_nhds (by simpa [nodeValue, hc] using hWp c))
    refine eventually_of_mem (Ioc_mem_nhdsGT hε₁) fun ε hε _ => hn.mono fun n hn z hz h1 h2 => ?_
    exact hn z hz (nodeBall_mono _ hε.1 hε.2 h1) (nodeBall_mono _ hε.1 hε.2 (not_not.1 h2))
  obtain ⟨ε, hrad, hnk, hε⟩ :=
    ((eventually_radius hd hs fun c => ⟨hWo c, hWp c⟩).and
      (hε₀.and self_mem_nhdsWithin)).exists
  have hcol : ∀ᶠ n in atTop, ∀ c, c ≠ D.root → ∀ x, x ∉ nodeBall (D.up c) ε →
      ((ψ (D.parent c) n)⁻¹ * ψ c n) • x ∈ nodeBall (D.down c) ε := by
    refine eventually_all.2 fun c => ?_
    rcases eq_or_ne c D.root with hc | hc
    · exact Eventually.of_forall fun _ h => absurd hc h
    exact ((hcollapse c hc).eventually_forall (isOpen_nodeBall _ ε).isClosed_compl.isCompact
      (fun h => h (mem_nodeBall_self _ hε)) (nodeBall_mem_nhds _ hε)).mono
      fun n hn _ x hx => hn x hx
  have hnk' : ∀ᶠ n in atTop, ∀ c, c ≠ D.root → ∀ z ∈ closedBall (0 : ℂ) 1,
      z ∈ D.downSet (ψ · n) ε c → z ∉ D.upCompl (ψ · n) ε c → u n z ∈ W c := by
    refine eventually_all.2 fun c => ?_
    rcases eq_or_ne c D.root with hc | hc
    · exact Eventually.of_forall fun _ h => absurd hc h
    exact (hnk c hc).mono fun n hn _ => hn
  filter_upwards [hcol, hnk', eventually_near hVo hdiag hd hs hconv hε] with n hcn hnn hfn
  have hsep : D.IsSeparated (ψ · n) ε :=
    { isAut := fun v hv => hauto v hv n
      collapse := hcn
      down_up := fun c hc hp => (hrad c hc).2.2.1 hp
      down_down := fun a c ha hc hne hp => (hrad c hc).2.2.2.1 a ha hne hp
      interior := fun c hc hcd hp => (hrad c hc).2.2.2.2 hcd hp }
  rw [D.homologyClass_toNodalDisc]
  exact hsep.discClass_eq hΓ h0 h1 hΓL hd hdb hs (hu n).1 (hu n).2 htube
    (fun c hc => (hrad c hc).1) (fun c hc => (hrad c hc).2.1) hnn hfn

end RootedData

end Symplectic.GromovCompactness
