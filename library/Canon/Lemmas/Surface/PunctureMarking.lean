/-
Markings of the universal central extension read in a punctured surface.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Lemmas.Surface.PuncturedExtension
import Canon.Lemmas.Surface.DiscFillingSurjective
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.PunctureGroup
import Canon.Lemmas.Surface.StandardGroup

/-!
# The extension read in a punctured surface is the standard one

For a closed surface of genus `g ≥ 1`, a point `p` and a base point `q` off it, the quotient of
`π₁(S ∖ p, q)` by the commutators with the kernel of its map to `π₁(S, q)` is isomorphic to
`FlatConnection.SurfaceGroupExtension g`, by an isomorphism over one of `π₁(S, q)` with the
surface group.
-/

open FlatConnection Set Function Metric Topology

noncomputable section

namespace Surface.PunctureMarking

/-- The map to the extension of the free group on its generators other than `J`. -/
def freeToExtension (g : ℕ) : FreeGroup (Fin g × Fin 2) →* SurfaceGroupExtension g :=
  FreeGroup.lift fun x => PresentedGroup.of (some x)

/-- The relator goes to `J`. -/
theorem freeToExtension_word (g : ℕ) :
    freeToExtension g (FreeGroup.mk (surfaceWord g)) = SurfaceGroupExtension.centre g := by
  have h : freeToExtension g =
      (PresentedGroup.mk (surfaceExtensionRels g)).comp (FreeGroup.map some) :=
    FreeGroup.ext_hom _ _ fun x => by simp [freeToExtension, PresentedGroup.of]
  have h1 := PresentedGroup.one_of_mem (Set.mem_insert
    (FreeGroup.map some (FreeGroup.mk (surfaceWord g)) * (FreeGroup.of none)⁻¹)
    (Set.range fun x => FreeGroup.of none * FreeGroup.of (some x) * (FreeGroup.of none)⁻¹ *
      (FreeGroup.of (some x))⁻¹))
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [h]
  exact h1

/-- `J` is central. -/
theorem centre_mem_center (g : ℕ) :
    SurfaceGroupExtension.centre g ∈ Subgroup.center (SurfaceGroupExtension g) := by
  rw [Subgroup.mem_center_iff]
  intro h
  have hh : h ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := surfaceExtensionRels g))) :=
    by rw [PresentedGroup.closure_range_of]; trivial
  induction hh using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨o, rfl⟩ := hy
    rcases o with - | x
    · rfl
    · have h1 := PresentedGroup.one_of_mem (show FreeGroup.of none * FreeGroup.of (some x) *
        (FreeGroup.of none)⁻¹ * (FreeGroup.of (some x))⁻¹ ∈ surfaceExtensionRels g from
          Set.mem_insert_of_mem _ ⟨x, rfl⟩)
      simp only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] at h1
      exact h1.symm
  | one => simp
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | inv a _ ha => exact (Commute.inv_left ha).eq

/-- A group free on the generators, with the normal closure of the relator, gives the extension. -/
theorem exists_mulEquiv_extension {G : Type*} [Group G] {g : ℕ}
    (ψ : G ≃* FreeGroup (Fin g × Fin 2)) (K : Subgroup G) [K.Normal]
    (hK : K = Subgroup.normalClosure {ψ.symm (FreeGroup.mk (surfaceWord g))}) :
    ∃ μ : G ⧸ ⁅(⊤ : Subgroup G), K⁆ ≃* SurfaceGroupExtension g, ∀ y,
      SurfaceGroupExtension.toSurfaceGroup g (μ (QuotientGroup.mk y)) =
        PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} (ψ y) := by
  set r₀ := ψ.symm (FreeGroup.mk (surfaceWord g)) with hr₀
  let Φ : G →* SurfaceGroupExtension g := (freeToExtension g).comp ψ.toMonoidHom
  have hKc : K ≤ (Subgroup.center (SurfaceGroupExtension g)).comap Φ := by
    rw [hK]
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    change freeToExtension g (ψ (ψ.symm _)) ∈ Subgroup.center _
    rw [ψ.apply_symm_apply, freeToExtension_word]
    exact centre_mem_center g
  have hΦ : ⁅(⊤ : Subgroup G), K⁆ ≤ Φ.ker := by
    refine Subgroup.commutator_le.2 fun a _ b hb => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.1 (hKc hb) (Φ a)
  let f : Option (Fin g × Fin 2) → G ⧸ ⁅(⊤ : Subgroup G), K⁆ :=
    fun o => o.elim (QuotientGroup.mk r₀) fun x => QuotientGroup.mk (ψ.symm (FreeGroup.of x))
  have hlift : (FreeGroup.lift f).comp (FreeGroup.map some) =
      (QuotientGroup.mk' _).comp ψ.symm.toMonoidHom :=
    FreeGroup.ext_hom _ _ fun x => by simp [f]
  have hf : ∀ r ∈ surfaceExtensionRels g, FreeGroup.lift f r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, mul_inv_eq_one, ← MonoidHom.comp_apply, hlift, FreeGroup.lift_apply_of]
      rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, f, Option.elim_none, Option.elim_some,
        ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
      rw [QuotientGroup.eq_one_iff, Subgroup.commutator_comm, ← commutatorElement_def]
      refine Subgroup.commutator_mem_commutator ?_ (Subgroup.mem_top _)
      rw [hK]
      exact Subgroup.subset_normalClosure rfl
  let T := QuotientGroup.lift _ Φ hΦ
  let U : SurfaceGroupExtension g →* G ⧸ ⁅(⊤ : Subgroup G), K⁆ := PresentedGroup.toGroup hf
  have hUT : U.comp T = MonoidHom.id _ := by
    refine QuotientGroup.monoidHom_ext _ ?_
    have h : (U.comp (freeToExtension g)).comp ψ.toMonoidHom =
        (QuotientGroup.mk' ⁅(⊤ : Subgroup G), K⁆) := by
      have h' : U.comp (freeToExtension g) = (QuotientGroup.mk' _).comp ψ.symm.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun x => by simp [U, freeToExtension, f]
      rw [h']
      ext y
      simp
    exact h
  have hTU : T.comp U = MonoidHom.id _ := by
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp only [MonoidHom.comp_apply, U, PresentedGroup.toGroup.of, f, Option.elim_none]
      change freeToExtension g (ψ r₀) = _
      rw [hr₀, ψ.apply_symm_apply, freeToExtension_word]
      rfl
    · simp [T, U, Φ, f, freeToExtension]
  refine ⟨MonoidHom.toMulEquiv T U hUT hTU, fun y => ?_⟩
  have h : (SurfaceGroupExtension.toSurfaceGroup g).comp (freeToExtension g) =
      PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} :=
    FreeGroup.ext_hom _ _ fun x => by
      simp only [MonoidHom.comp_apply, freeToExtension, FreeGroup.lift_apply_of,
        SurfaceGroupExtension.toSurfaceGroup, PresentedGroup.toGroup.of, Option.elim_some]
      rfl
  exact DFunLike.congr_fun h (ψ y)

variable {S : Type*} [TopologicalSpace S]

/-- The inclusion of the punctured surface. -/
def inclusion (p : S) : C(({p}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A marking of the extension lies over the isomorphism `m` of the fundamental group at `q` with
the surface group. -/
def LiesOver {p : S} {q : ({p}ᶜ : Set S)} {g : ℕ}
    (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g)
    (m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}) : Prop :=
  ∀ y, SurfaceGroupExtension.toSurfaceGroup g (μ (QuotientGroup.mk y)) =
    m (FundamentalGroup.Concat.map (inclusion p) rfl y)

/-- The map of concatenation groups at the image base point is the induced map. -/
theorem concatMap_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y)) (x : X)
    (y : FundamentalGroup.Concat X x) :
    FundamentalGroup.Concat.map φ (rfl : φ x = φ x) y =
      MulOpposite.op (FundamentalGroup.map φ x y.unop) := by
  refine congrArg MulOpposite.op ?_
  change FundamentalGroup.mapOfEq φ rfl y.unop = _
  rw [FundamentalGroup.mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- Kernel of a map of groups seen through isomorphisms: a surjection whose kernel is the normal
closure of one element identifies the target with the one-relator group. -/
theorem exists_mulEquiv_presented {G H : Type*} [Group G] [Group H] {g : ℕ}
    (ψ : G ≃* FreeGroup (Fin g × Fin 2)) (j : G →* H) (hj : Function.Surjective j)
    (hker : j.ker = Subgroup.normalClosure {ψ.symm (FreeGroup.mk (surfaceWord g))}) :
    ∃ m : H ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)},
      ∀ y, m (j y) = PresentedGroup.mk {FreeGroup.mk (surfaceWord g)} (ψ y) := by
  have he : j.ker.map (ψ : G →* FreeGroup (Fin g × Fin 2)) =
      Subgroup.normalClosure {FreeGroup.mk (surfaceWord g)} := by
    rw [hker, Subgroup.map_normalClosure _ _ ψ.surjective, Set.image_singleton]
    simp
  refine ⟨(QuotientGroup.quotientKerEquivOfSurjective j hj).symm.trans
    (QuotientGroup.congr _ _ ψ he), fun y => ?_⟩
  have hy : (QuotientGroup.quotientKerEquivOfSurjective j hj).symm (j y) = QuotientGroup.mk y :=
    (MulEquiv.symm_apply_eq _).2 rfl
  change QuotientGroup.congr _ _ ψ he ((QuotientGroup.quotientKerEquivOfSurjective j hj).symm (j y)) = _
  rw [hy]
  rfl

/-- The free generators indexed by pairs. -/
def pairIndex (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  invFun x := if x.2 = 0 then .inl x.1 else .inr x.1
  left_inv a := by rcases a with i | i <;> simp
  right_inv x := by obtain ⟨i, j⟩ := x; fin_cases j <;> simp

/-- The surface relator in pairs is the surface word. -/
theorem congr_surfaceRelator (g : ℕ) :
    FreeGroup.freeGroupCongr (pairIndex g) (surfaceRelator g) = FreeGroup.mk (surfaceWord g) := by
  have hw : ∀ l : List (Fin g), FreeGroup.mk (l.flatMap fun i =>
      [((i, (0 : Fin 2)), true), ((i, 1), true), ((i, 0), false), ((i, 1), false)]) =
      (l.map fun i => FreeGroup.of (i, (0 : Fin 2)) * FreeGroup.of (i, 1) *
        (FreeGroup.of (i, 0))⁻¹ * (FreeGroup.of (i, 1))⁻¹).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_cons, List.prod_cons, ← FreeGroup.mul_mk, ih]
      rfl
  rw [surfaceWord, hw, surfaceRelator, List.ofFn_eq_map, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  simp [pairIndex]

/-- The marking exists for the standard surface, at one puncture and one base point. -/
theorem exists_liesOver_standard {g : ℕ} (hg : 0 < g) :
    ∃ (p : standard g) (q : ({p}ᶜ : Set (standard g))) (μ : PuncturedExtension p q ≃*
      SurfaceGroupExtension g) (m : _), LiesOver μ m := by
  classical
  open BandModel in
  obtain ⟨D, Hh, hD, -, hH⟩ := (BandModel.isMarked_carrier hg).exists_homeomorph_compl_discs
  have hDinj := (hD 0).injective
  have hset : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = D 0 '' ball 0 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      rwa [show j = 0 from Fin.ext (by omega)] at hj
    · exact fun h => ⟨0, h⟩
  have hmem : ∀ z : Circle, D 0 (circlePlane z) ∈
      (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
    intro z
    rw [hset]
    rintro ⟨v, hv, hvz⟩
    rw [hDinj hvz, mem_ball_zero_iff, norm_circlePlane] at hv
    exact lt_irrefl _ hv
  let ι : C(↥(BandModel.carrier g), standard g) := ⟨fun a => (Hh a : standard g), by fun_prop⟩
  have hι : IsEmbedding ι := IsEmbedding.subtypeVal.comp Hh.isEmbedding
  have hrange : range ι = (D 0 '' ball 0 1)ᶜ := by
    rw [← hset]
    ext x
    exact ⟨by rintro ⟨a, rfl⟩; exact (Hh a).2, fun hx => ⟨Hh.symm ⟨x, hx⟩, by simp [ι]⟩⟩
  let c : C(Circle, ↥(BandModel.carrier g)) :=
    ⟨fun z => Hh.symm ⟨D 0 (circlePlane z), hmem z⟩,
      Hh.symm.continuous.comp (Continuous.subtype_mk
        ((hD 0).continuous.comp continuous_circlePlane) _)⟩
  have hc : ∀ z, ι (c z) = D 0 (circlePlane z) := fun z => by simp [ι, c]
  obtain ⟨ψ, hψ⟩ := BandModel.exists_mulEquiv_circleLoop hg c fun i hi s => by
    have hs : (BandModel.chain g)[i] s ∈ BandModel.carrier g :=
      (BandModel.isMarked_carrier hg).subset _ (List.getElem_mem hi) ⟨s, rfl⟩
    have h2 : c (Circle.exp (2 * Real.pi * ((i + s) / (BandModel.chain g).length))) =
        ⟨(BandModel.chain g)[i] s, hs⟩ := by
      show Hh.symm ⟨D 0 (circlePlane _), hmem _⟩ = _
      rw [Homeomorph.symm_apply_eq]
      refine Subtype.ext ?_
      rw [hH i hi s hs, mul_div_assoc]
    rw [h2]
  have : PathConnectedSpace ↥(BandModel.carrier g) :=
    isPathConnected_iff_pathConnectedSpace.1 (BandModel.isPathConnected_carrier g)
  obtain ⟨hkill, hfill⟩ := existsUnique_monoidHom_of_compl_disc (D 0) (hD 0) ι hι hrange c hc
    (FundamentalGroup.circleLoop c) fun _ => rfl
  set p := D 0 0
  have hne : ∀ a, ι a ∈ ({p}ᶜ : Set (standard g)) := fun a e => by
    have h : ι a ∈ range ι := ⟨a, rfl⟩
    rw [hrange] at h
    exact h ⟨0, mem_ball_self one_pos, e.symm⟩
  let ι' : C(↥(BandModel.carrier g), ({p}ᶜ : Set (standard g))) :=
    ⟨fun a => ⟨ι a, hne a⟩, ι.continuous.subtype_mk _⟩
  let iso := MulEquiv.ofBijective (FundamentalGroup.map ι' (c 1))
    (PunctureGroup.bijective_map_compl_disc (hD 0) ι' hι hrange (c 1))
  set lp : FundamentalGroup ↥(BandModel.carrier g) (c 1) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c)) with hlp
  have hkerι : (FundamentalGroup.map ι (c 1)).ker = Subgroup.normalClosure {lp} := by
    refine le_antisymm ?_ (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hkill))
    obtain ⟨Ψ, hΨ, -⟩ := hfill (QuotientGroup.mk' (Subgroup.normalClosure {lp}))
      ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl))
    intro y hy
    rw [← QuotientGroup.eq_one_iff]
    have h := DFunLike.congr_fun hΨ y
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hy] at h
    exact h.symm.trans (map_one Ψ)
  let q : ({p}ᶜ : Set (standard g)) := ι' (c 1)
  let e : FundamentalGroup.Concat ({p}ᶜ : Set (standard g)) q ≃* FreeGroup (Fin g × Fin 2) :=
    ((MulEquiv.op iso).symm.trans (MulEquiv.inv' _).symm).trans
      (ψ.trans (FreeGroup.freeGroupCongr (pairIndex g)))
  have hι' : ∀ y, FundamentalGroup.Concat.map (inclusion p) (rfl : inclusion p q = inclusion p q)
      (MulOpposite.op (iso y)) = MulOpposite.op (FundamentalGroup.map ι (c 1) y) := fun y => by
    rw [concatMap_rfl, MulOpposite.unop_op]
    exact congrArg MulOpposite.op (FundamentalGroup.map_comp_apply (inclusion p) ι' (c 1) y).symm
  have hsurj : Function.Surjective (FundamentalGroup.Concat.map (inclusion p) (rfl :
      inclusion p q = inclusion p q)) := fun z => by
    obtain ⟨y, hy⟩ := map_surjective_of_compl_disc (D 0) (hD 0) ι hι hrange (c 1) z.unop
    exact ⟨MulOpposite.op (iso y), by rw [hι', hy]; rfl⟩
  have hker : (FundamentalGroup.Concat.map (inclusion p) (rfl :
      inclusion p q = inclusion p q)).ker =
      Subgroup.normalClosure {e.symm (FreeGroup.mk (surfaceWord g))} := by
    have hlp' : e.symm (FreeGroup.mk (surfaceWord g)) = (MulOpposite.op (iso lp))⁻¹ := by
      rw [MulEquiv.symm_apply_eq, ← congr_surfaceRelator, ← hψ]
      simp [e, hlp]
    let E : FundamentalGroup ↥(BandModel.carrier g) (c 1) ≃*
        FundamentalGroup.Concat ({p}ᶜ : Set (standard g)) q :=
      (MulEquiv.inv' _).trans (MulEquiv.op iso)
    have hmap : (FundamentalGroup.map ι (c 1)).ker.map E.toMonoidHom =
        (FundamentalGroup.Concat.map (inclusion p) (rfl : inclusion p q = inclusion p q)).ker := by
      ext z
      rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker]
      obtain ⟨y, rfl⟩ := E.surjective z
      rw [MulEquiv.symm_apply_apply]
      change _ ↔ FundamentalGroup.Concat.map (inclusion p) rfl (MulOpposite.op (iso y⁻¹)) = 1
      rw [hι']
      refine Iff.trans ?_ (MulOpposite.op_eq_one_iff _).symm
      rw [map_inv]
      exact inv_eq_one.symm
    rw [← hmap, hkerι, Subgroup.map_normalClosure _ _ E.surjective, Set.image_singleton, hlp']
    congr 2
  obtain ⟨μ, hμ⟩ := exists_mulEquiv_extension e (punctureKernel p q) hker
  obtain ⟨m, hm⟩ := exists_mulEquiv_presented e _ hsurj hker
  exact ⟨p, q, μ, m, fun y => (hμ y).trans (hm y).symm⟩

/-- An element lies in the puncture kernel when it dies in `π₁(S)`. -/
theorem mem_punctureKernel {p : S} {q : ({p}ᶜ : Set S)}
    {y : FundamentalGroup.Concat ({p}ᶜ : Set S) q} :
    y ∈ punctureKernel p q ↔
      FundamentalGroup.Concat.map (inclusion p) (rfl : inclusion p q = inclusion p q) y = 1 :=
  Iff.rfl

/-- **The extension read in the punctured surface is the standard one**, for every closed oriented
surface of positive genus, puncture and base point, over an isomorphism of the fundamental group of
the surface with the surface group. -/
theorem exists_liesOver {g : ℕ} (hg : 0 < g) [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (hS : IsOfType S g 0 0) (p : S) (q : ({p}ᶜ : Set S)) :
    ∃ (μ : PuncturedExtension p q ≃* SurfaceGroupExtension g) (m : _), LiesOver μ m := by
  classical
  obtain ⟨p₀, q₀, μ₀, m₀, hμ₀⟩ := exists_liesOver_standard hg
  have hconn : ConnectedSpace S := hS.connectedSpace
  have hpc := (hS.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  obtain ⟨D₀, P, -, -, -, hcard, ⟨e₀⟩⟩ := id hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hcard
  have huniv : ((⋃ j, D₀ j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
      univ := by simp
  let e : S ≃ₜ standard g :=
    e₀.trans ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ _))
  have : T2Space S := e.isEmbedding.t2Space
  have hplanar : ∀ x : S, IsPlanarAt x := fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩
  obtain ⟨k, hk, -⟩ := exists_homeomorph_map_eq_of_finite hplanar Set.finite_empty
    (Set.notMem_empty p) (Set.notMem_empty (e.symm p₀))
  let h : S ≃ₜ standard g := k.trans e
  have hhp : h p = p₀ := by simp [h, hk]
  let H : ({p}ᶜ : Set S) ≃ₜ ({p₀}ᶜ : Set (standard g)) := h.subtype fun x => by
    change x ≠ p ↔ h x ≠ p₀
    rw [← hhp, not_iff_not]
    exact h.injective.eq_iff.symm
  have hpc' : PathConnectedSpace ({p₀}ᶜ : Set (standard g)) :=
    H.surjective.pathConnectedSpace H.continuous
  let γ := PathConnectedSpace.somePath (H q) q₀
  let A : FundamentalGroup.Concat ({p}ᶜ : Set S) q ≃*
      FundamentalGroup.Concat ({p₀}ᶜ : Set (standard g)) q₀ :=
    (MulEquiv.op (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective H q))).trans
      (FundamentalGroup.Concat.basepointChange γ)
  let B : FundamentalGroup.Concat S q ≃* FundamentalGroup.Concat (standard g) q₀ :=
    (MulEquiv.op (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective h q.1))).trans
      (FundamentalGroup.Concat.basepointChange (γ.map (inclusion p₀).continuous))
  have hAB : ∀ y, FundamentalGroup.Concat.map (inclusion p₀) (rfl :
      inclusion p₀ q₀ = inclusion p₀ q₀) (A y) =
      B (FundamentalGroup.Concat.map (inclusion p) (rfl : inclusion p q = inclusion p q) y) := by
    intro y
    rw [concatMap_rfl, concatMap_rfl]
    refine congrArg MulOpposite.op ?_
    change FundamentalGroup.map (inclusion p₀) q₀ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map (H : C(({p}ᶜ : Set S), ({p₀}ᶜ : Set (standard g)))) q y.unop)) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.map (inclusion p₀).continuous)
        (FundamentalGroup.map (h : C(S, standard g)) q.1 (FundamentalGroup.map (inclusion p) q y.unop))
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    refine congrArg _ ?_
    exact (FundamentalGroup.map_comp_apply (inclusion p₀)
      (H : C(({p}ᶜ : Set S), ({p₀}ᶜ : Set (standard g)))) q y.unop).symm.trans
      (FundamentalGroup.map_comp_apply (h : C(S, standard g)) (inclusion p) q y.unop)
  have hK : (punctureKernel p q).map (A : FundamentalGroup.Concat ({p}ᶜ : Set S) q →*
      FundamentalGroup.Concat ({p₀}ᶜ : Set (standard g)) q₀) = punctureKernel p₀ q₀ := by
    ext z
    obtain ⟨y, rfl⟩ := A.surjective z
    refine (Subgroup.mem_map_iff_mem (show Function.Injective (A : FundamentalGroup.Concat
      ({p}ᶜ : Set S) q →* FundamentalGroup.Concat ({p₀}ᶜ : Set (standard g)) q₀) from A.injective)
      (x := y)).trans ?_
    rw [mem_punctureKernel, mem_punctureKernel]
    change _ ↔ _ = (1 : FundamentalGroup.Concat (standard g) q₀)
    rw [hAB]
    exact (MulEquiv.map_eq_one_iff B).symm
  refine ⟨(QuotientGroup.congr _ _ A (by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ A.surjective, hK])).trans μ₀,
      B.trans m₀, fun y => ?_⟩
  exact (hμ₀ (A y)).trans (congrArg m₀ (hAB y))

end Surface.PunctureMarking
