/-
A symmetric homeomorphism isotopic to the identity descends to one isotopic to the identity.
-/
import Canon.Lemmas.Braid.InvolutionEven
import Canon.Lemmas.Surface.BirmanHilden.Mirror
import Canon.Lemmas.Surface.BirmanHilden.SphereClass
import Canon.Lemmas.Surface.PointPush.ContinuousPush

/-!
# Symmetric homeomorphisms isotopic to the identity

Let `q : S → OnePoint ℂ` be branched over an odd number `n ≥ 5` of numbers and `∞`.  A
homeomorphism `f` over `g` that is isotopic to the identity moves the point over `∞` around a
symmetric track, so the isotopy can keep that point in place; then the word of `g` acts on the
free product of groups of order two by one conjugation, and `g` is isotopic to the identity on
the marked sphere.

## Main results

* `Surface.BirmanHilden.isotopicThrough_fixing_of_symmetric`: the isotopy can fix the point over
  `∞`.
* `Surface.BirmanHilden.exists_conj_of_fixing`: the word of `g` then acts by one conjugation.
* `Surface.BirmanHilden.isotopicThrough_one_of_symmetric`: the descended map is isotopic to `1`.
* `Surface.BirmanHilden.not_isotopicThrough_deck`: the deck transformation is not isotopic to
  `1`.
-/

open OnePoint Set Topology unitInterval Manifold
open InvolutionProduct
open Homeomorph (IsotopicThrough fixing)
open Braid.SphereMotion

noncomputable section

/-- A class with `X · P = P · Y` is `P · Y · P⁻¹`. -/
theorem Path.Homotopic.Quotient.eq_trans_of_trans_eq {X : Type*} [TopologicalSpace X] {a b : X}
    {A : Path.Homotopic.Quotient a a} {B : Path.Homotopic.Quotient b b}
    {P : Path.Homotopic.Quotient a b} (h : A.trans P = P.trans B) :
    A = P.trans (B.trans P.symm) := by
  have h1 := congrArg (fun r => r.trans P.symm) h
  simpa [Path.Homotopic.Quotient.trans_assoc] using h1

namespace Surface.BirmanHilden

variable {n : ℕ} {S : Type*} [TopologicalSpace S] {q : S → OnePoint ℂ}

/-- The group of the surface has trivial centre. -/
theorem eq_one_of_mem_center (hn : 5 ≤ n) (hodd : Odd n) (hq : IsBranchedOver n q) {a : S}
    (ha : q a = basePoint n) {z : FundamentalGroup S a}
    (hz : z ∈ Subgroup.center (FundamentalGroup S a)) : z = 1 := by
  obtain ⟨φ₀, hφ1, hφ2, -⟩ := exists_freeBasis (n := n) (by omega)
  set a' : ↥(q ⁻¹' (branchSet n)ᶜ) := ⟨a, by rw [mem_preimage, ha]; exact (basePoint n).2⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : FundamentalGroup (Compl n) ((branchSet n)ᶜ.restrictPreimage q a') ≃*
      FreeGroup (Fin n), IsFreeBasis φ := by
    rw [show (branchSet n)ᶜ.restrictPreimage q a' = basePoint n from Subtype.ext ha]
    exact ⟨φ₀, hφ1, hφ2⟩
  obtain ⟨Θ, hinj, hrange, -⟩ := exists_orbifoldHom (by omega) hq a' hφ
  refine hinj ((SphereOrbifold.eq_one_of_commute_even hn hodd fun u hu => ?_).trans
    (map_one Θ).symm)
  obtain ⟨w, rfl⟩ : u ∈ Θ.range := hrange ▸ MonoidHom.mem_ker.2 hu
  exact (Commute.map (Subgroup.mem_center_iff.1 hz w).symm Θ)

/-- The group at any point has trivial centre. -/
theorem eq_one_of_mem_center_at (hn : 5 ≤ n) (hodd : Odd n) (hq : IsBranchedOver n q)
    [PathConnectedSpace S] {x : S} {z : FundamentalGroup S x}
    (hz : z ∈ Subgroup.center (FundamentalGroup S x)) : z = 1 := by
  obtain ⟨a, -, -, ha, -⟩ := exists_fiber hq
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x a)
  refine e.injective ((eq_one_of_mem_center hn hodd hq ha ?_).trans (map_one e).symm)
  refine Subgroup.mem_center_iff.2 fun w => ?_
  have h := congrArg e (Subgroup.mem_center_iff.1 hz (e.symm w))
  rwa [map_mul, map_mul, e.apply_symm_apply] at h

/-- Lifts of homotopic loops of the complement that start at one point end at one point. -/
theorem eq_of_map_path_eq (hq : IsBranchedOver n q) {a b : ↥(q ⁻¹' (branchSet n)ᶜ)}
    (d : Path a b) (c : Path a a)
    (hb : (branchSet n)ᶜ.restrictPreimage q a = (branchSet n)ᶜ.restrictPreimage q b)
    (h : Path.Homotopic.Quotient.mk ((d.map hq.continuous).cast rfl hb) =
      Path.Homotopic.Quotient.mk (c.map hq.continuous)) : b = a := by
  have hmemB : ∀ y : OnePoint ℂ × ℝ, y ∈ (lineBranch n)ᶜ ↔ y.1 ∈ (branchSet n)ᶜ := fun y => by
    simp [lineBranch]
  have hmemE : ∀ y : S × ℝ, y ∈ Prod.map q (id : ℝ → ℝ) ⁻¹' (lineBranch n)ᶜ ↔
      y.1 ∈ q ⁻¹' (branchSet n)ᶜ := fun y => by simp [lineBranch]
  have cov := BranchedCover.isCoveringMap_restrictPreimage (p := Prod.map q (id : ℝ → ℝ)) hq
  let e : (lineBranch n)ᶜ.restrictPreimage (Prod.map q (id : ℝ → ℝ)) ⁻¹'
      {levelZero hmemB ((branchSet n)ᶜ.restrictPreimage q a)} :=
    ⟨levelZero hmemE a, Subtype.ext rfl⟩
  have hd := cov.monodromy_mk_eq_of_lift
    (((d.map hq.continuous).cast rfl hb).map (levelZero hmemB).continuous) e
    (Γ := fun t => levelZero hmemE (d t)) ((levelZero hmemE).continuous.comp d.continuous)
    (fun _ => Subtype.ext rfl) (by rw [d.source])
  have hc := cov.monodromy_mk_eq_of_lift
    ((c.map hq.continuous).map (levelZero hmemB).continuous) e
    (Γ := fun t => levelZero hmemE (c t)) ((levelZero hmemE).continuous.comp c.continuous)
    (fun _ => Subtype.ext rfl) (by rw [c.source])
  rw [Path.Homotopic.Quotient.mk_map, h, ← Path.Homotopic.Quotient.mk_map, hc, c.target,
    d.target] at hd
  exact Subtype.ext (congrArg (fun y => y.1.1) hd).symm

/-- **A map fixing the point over `∞` gives a conjugation.**  Its parity says whether the map
fixes a given point over the base point. -/
theorem exists_conj_of_fixing (hn : 3 ≤ n) (hq : IsBranchedOver n q) {x : S} (hx : q x = ∞)
    {f : S ≃ₜ S} (w : List (Fin (n - 1) × Bool))
    (hfw : ∀ y, q (f y) = wordSphere w (q y)) (hf : IsotopicThrough (fixing {x}) f 1)
    {a₀ : S} (ha₀ : q a₀ = basePoint n) :
    ∃ u : InvolutionProduct ℕ,
      (∀ k : Fin n,
        toInvolutions n (Braid.artinWordEquiv w (FreeGroup.of k)) = u * gen k.val * u⁻¹) ∧
      (InvolutionProduct.parity u = 1 → f a₀ = a₀) := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hf.symm
  set U : Set S := q ⁻¹' ({∞}ᶜ : Set (OnePoint ℂ)) with hUdef
  set E' : Set S := q ⁻¹' (branchSet n)ᶜ with hE'def
  have hEU : E' ⊆ U := fun y hy h => hy (by rw [mem_singleton_iff.1 h]; exact mem_insert _ _)
  have hKU : ∀ t, ∀ y ∈ U, K (t, y) ∈ U := fun t y hy h => by
    obtain ⟨k, hk, hkK⟩ := hK t
    have hky : k y = k x := by
      rw [hk x (mem_singleton x), hkK]
      exact hq.eq_of_mem (hx ▸ mem_insert _ _) ((mem_singleton_iff.1 h).trans hx.symm)
    exact hy (by rw [mem_singleton_iff, k.injective hky, hx])
  have hfE : ∀ y ∈ E', f y ∈ E' := fun y hy h => by
    have h1 : wordSphere w '' branchSet n = branchSet n :=
      hq.image_branchSet f _ hfw
    rw [hfw, ← h1] at h
    obtain ⟨z, hz, hzy⟩ := h
    exact hy ((wordSphere w).injective hzy ▸ hz)
  have hfU : ∀ y ∈ U, f y ∈ U := fun y hy => by rw [← hK1 y]; exact hKU 1 y hy
  obtain ⟨φ₀, hφ1, hφ2, hφw⟩ := exists_freeBasis (n := n) (by omega)
  set a : ↥E' := ⟨a₀, by rw [hE'def, mem_preimage, ha₀]; exact (basePoint n).2⟩
  set qE : C(↥E', Compl n) := ⟨_, hq.continuous⟩ with hqE
  have hqa : (branchSet n)ᶜ.restrictPreimage q a = basePoint n := Subtype.ext ha₀
  obtain ⟨φ, hφ, hφa⟩ : ∃ φ : FundamentalGroup (Compl n) ((branchSet n)ᶜ.restrictPreimage q a) ≃*
      FreeGroup (Fin n), IsFreeBasis φ ∧ ∀ (h : C(Compl n, Compl n)),
        (∀ (z : ℂ) (hz : (z : OnePoint ℂ) ∈ (branchSet n)ᶜ), (h ⟨z, hz⟩ : OnePoint ℂ) =
          ((Braid.Straighten.wordMap w w.length z : ℂ) : OnePoint ℂ)) →
        ∀ (hb : h ((branchSet n)ᶜ.restrictPreimage q a) = (branchSet n)ᶜ.restrictPreimage q a) g,
          φ (FundamentalGroup.mapOfEq h hb g) = Braid.artinWordEquiv w (φ g) := by
    rw [hqa]
    exact ⟨φ₀, ⟨hφ1, hφ2⟩, hφw w⟩
  obtain ⟨Θ, -, -, hΘsurj, hΘ⟩ := exists_involutionHom (by omega) hq a hφ hEU
  obtain ⟨-, -, -, -, hqrange, -, -⟩ := exists_orbifoldHom (by omega) hq a hφ
  -- the isotopy on the surface minus the point, and the map
  let fU : C(↥U, ↥U) := ⟨fun y => ⟨f y, hfU y y.2⟩, by fun_prop⟩
  let fE : C(↥E', ↥E') := ⟨fun y => ⟨f y, hfE y y.2⟩, by fun_prop⟩
  let A : (ContinuousMap.id ↥U).Homotopy fU :=
    { toFun := fun p => ⟨K (p.1, (p.2 : S)), hKU p.1 _ p.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun y => Subtype.ext (hK0 y)
      map_one_left := fun y => Subtype.ext (hK1 y) }
  let incl : C(↥E', ↥U) := preimageIncl q hEU
  -- a path off the marked points with the class of the track
  have := hq.pathConnectedSpace
  let e : Path a (fE a) := PathConnectedSpace.somePath _ _
  let τ : Path (incl a) (incl (fE a)) := A.evalAt (incl a)
  obtain ⟨l, hl⟩ := hΘsurj (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (τ.trans (e.map incl.continuous).symm)))
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  let d : Path a (fE a) := l.trans e
  have hd : Path.Homotopic.Quotient.mk (d.map incl.continuous) = Path.Homotopic.Quotient.mk τ := by
    have h1 : Path.Homotopic.Quotient.mk (l.map incl.continuous) =
        (Path.Homotopic.Quotient.mk τ).trans
          (Path.Homotopic.Quotient.mk (e.map incl.continuous)).symm := hl
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, h1,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hbase : wordSphere w (basePoint n : OnePoint ℂ) = basePoint n := by
    rw [coe_basePoint]
    exact congrArg ((↑) : ℂ → OnePoint ℂ) (Braid.Straighten.wordMap_base w _)
  have hqf : qE (fE a) = qE a := Subtype.ext <| by
    show q (f a₀) = q a₀
    rw [hfw, ha₀, hbase]
  let hW : C(Compl n, Compl n) := ⟨fun z => ⟨wordSphere w z, fun hm => by
    obtain ⟨v, hv, hvz⟩ := (hq.image_branchSet f _ hfw).symm.le hm
    exact z.2 ((wordSphere w).injective hvz ▸ hv)⟩, by fun_prop⟩
  have hWb : hW (qE a) = qE a := Subtype.ext <| by
    show wordSphere w (q a₀) = q a₀
    rw [ha₀, hbase]
  let D : Path (qE a) (qE a) := (d.map qE.continuous).cast rfl hqf.symm
  set Z := φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk D)) with hZ
  -- the conjugation on the classes of the loops of the unbranched part
  have hmain : ∀ g, fold (φ (FundamentalGroup.map qE a g)) =
      (fold Z)⁻¹ * fold (Braid.artinWordEquiv w (φ (FundamentalGroup.map qE a g))) * fold Z := by
    intro g
    obtain ⟨c, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    set c' : Path a a := d.trans ((c.map fE.continuous).trans d.symm) with hc'
    have hU : FundamentalGroup.map incl a (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk c)) = FundamentalGroup.map incl a (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk c')) := by
      show Path.Homotopic.Quotient.mk (c.map incl.continuous) =
        Path.Homotopic.Quotient.mk (c'.map incl.continuous)
      have h1 : Path.Homotopic.Quotient.mk (c'.map incl.continuous) =
          (Path.Homotopic.Quotient.mk (d.map incl.continuous)).trans
            ((Path.Homotopic.Quotient.mk ((c.map fE.continuous).map incl.continuous)).trans
              (Path.Homotopic.Quotient.mk (d.map incl.continuous)).symm) := by
        simp only [hc', Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm]
      rw [h1, hd]
      refine Path.Homotopic.Quotient.eq_trans_of_trans_eq ?_
      exact Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt A (c.map incl.continuous))
    have h := congrArg Θ hU
    rw [hΘ, hΘ] at h
    refine h.trans ?_
    set C : Path (qE a) (qE a) := c.map qE.continuous with hCdef
    set C' : Path (qE a) (qE a) := (C.map hW.continuous).cast hWb.symm hWb.symm with hC'def
    have hsplit : c'.map qE.continuous = D.trans (C'.trans D.symm) := by
      ext t
      simp only [hc', hC'def, hCdef, D, Path.trans_apply, Path.cast_coe, Path.map_coe,
        Function.comp_apply, Path.symm_apply]
      split_ifs <;> first | rfl | exact hfw _
    have hC : φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk C')) =
        Braid.artinWordEquiv w (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk C))) := by
      rw [← hφa hW (fun z hz => rfl) hWb, FundamentalGroup.mapOfEq_apply]
      rfl
    rw [← map_inv fold, ← map_mul, ← map_mul, hZ, ← map_inv φ]
    refine congrArg fold ?_
    rw [show Braid.artinWordEquiv w (φ (FundamentalGroup.map qE a
        (Path.Homotopic.Quotient.mk c))) = _ from hC.symm, ← map_mul φ, ← map_mul φ]
    refine congrArg φ ?_
    show Path.Homotopic.Quotient.mk (c'.map qE.continuous) = _
    rw [hsplit]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rfl
  -- the classes are those of even words
  have heven : ∀ g : FreeGroup (Fin n), InvolutionProduct.parity (fold g) = 1 →
      fold g = (fold Z)⁻¹ * fold (Braid.artinWordEquiv w g) * fold Z := fun g hg => by
    obtain ⟨m, hm⟩ : φ.symm g ∈ (FundamentalGroup.map qE a).range := by
      rw [hqrange, MonoidHom.mem_ker]
      show InvolutionProduct.parity (fold (φ (φ.symm g))) = 1
      rwa [φ.apply_symm_apply]
    have h := hmain m
    rwa [hm, φ.apply_symm_apply] at h
  let Jn : InvolutionProduct (Fin n) →* InvolutionProduct ℕ :=
    InvolutionProduct.lift (fun k => gen k.val) fun _ => gen_mul_gen _
  have hJ : ∀ g, Jn (fold g) = toInvolutions n g := fun g =>
    DFunLike.congr_fun (FreeGroup.ext_hom (Jn.comp fold) (toInvolutions n) fun k => by simp [Jn]) g
  set u := toInvolutions n Z with hu
  let y : ℕ → InvolutionProduct ℕ := fun i => if h : i < n then
    u⁻¹ * toInvolutions n (Braid.artinWordEquiv w (FreeGroup.of ⟨i, h⟩)) * u else gen i
  refine ⟨u, fun k => ?_, fun hpar => ?_⟩
  swap
  · obtain ⟨m, hm⟩ : φ.symm Z ∈ (FundamentalGroup.map qE a).range := by
      rw [hqrange, MonoidHom.mem_ker]
      show InvolutionProduct.parity (fold (φ (φ.symm Z))) = 1
      rw [φ.apply_symm_apply, ← hpar, hu, ← hJ]
      exact DFunLike.congr_fun (InvolutionProduct.hom_ext
        (f := InvolutionProduct.parity) (g := InvolutionProduct.parity.comp Jn)
        fun i => by simp [Jn]) (fold Z)
    obtain ⟨c, rfl⟩ := Path.Homotopic.Quotient.mk_surjective m
    exact congrArg Subtype.val (eq_of_map_path_eq hq d c hqf.symm
      ((φ.symm_apply_apply _).symm.trans hm.symm))
  have hy := InvolutionProduct.eq_gen_of_mul_eq (a := 0) (b := 1) (c := 2) (by omega) (by omega)
    (by omega) (s := {i | i < n}) (show (0 : ℕ) < n by omega) (show 1 < n by omega)
    (show 2 < n by omega) y (fun i (hi : i < n) j (hj : j < n) => by
      have h := congrArg Jn (heven (FreeGroup.of ⟨i, hi⟩ * FreeGroup.of ⟨j, hj⟩)
        (by simp [← ofAdd_add, CharTwo.add_self_eq_zero]))
      simp only [map_mul, map_inv, hJ, toInvolutions_of] at h
      simp only [y, dif_pos hi, dif_pos hj, hu]
      rw [h]
      group) (i := k.val) k.isLt
  simp only [y, dif_pos k.isLt, Fin.eta] at hy
  rw [← hy]
  group

/-- The inverses of a continuous family of homeomorphisms of a compact Hausdorff space form a
continuous family. -/
theorem continuous_symm_family {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace T] [CompactSpace X] [T2Space T] [T2Space X] {F : T → X ≃ₜ X}
    (hF : Continuous fun p : T × X => F p.1 p.2) :
    Continuous fun p : T × X => (F p.1).symm p.2 := by
  let e : T × X ≃ T × X :=
    { toFun := fun p => (p.1, F p.1 p.2)
      invFun := fun p => (p.1, (F p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : Continuous e := continuous_fst.prodMk hF
  exact continuous_snd.comp (Continuous.continuous_symm_of_equiv_compact_to_t2 he)

variable {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {J : ModelWithCorners ℝ E H} [T2Space S] [ChartedSpace H S]
  [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) S] [J.Boundaryless]

/-- **The isotopy can fix the point over `∞`.** -/
theorem isotopicThrough_fixing_of_symmetric (hn : 5 ≤ n) (hodd : Odd n) (hq : IsBranchedOver n q)
    [PathConnectedSpace S] (o : Manifold.Orientation J S) {ι : S ≃ₜ S}
    (hι : ∀ x, q (ι x) = q x) (hne : (ι : S → S) ≠ id) {f : S ≃ₜ S}
    {g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hfg : ∀ x, q (f x) = g (q x))
    (hf : IsotopicThrough (⊤ : Subgroup (S ≃ₜ S)) f 1) {x : S} (hx : q x = ∞) :
    IsotopicThrough (fixing {x}) f 1 := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hf.symm
  choose F _ hFK using hK
  have hFc : Continuous fun p : I × S => F p.1 p.2 := by simpa only [hFK] using K.continuous
  have hF0 : F 0 = 1 := Homeomorph.ext fun y => (hFK 0 y).trans (hK0 y)
  have hF1 : F 1 = f := Homeomorph.ext fun y => (hFK 1 y).trans (hK1 y)
  have hfix := hq.deck_apply_eq_self_iff ι.continuous hι hne
  have hxP : q x ∈ branchSet n := by rw [hx]; exact mem_insert _ _
  have hιx : ι x = x := (hfix x).2 hxP
  have hfxP : q (f x) ∈ branchSet n := by
    rw [hfg, ← hq.image_branchSet f g hfg]
    exact mem_image_of_mem _ hxP
  have hιfx : ι (f x) = f x := (hfix _).2 hfxP
  -- the isotopy and its mirror image
  let A : (ContinuousMap.id S).Homotopy (f : C(S, S)) :=
    { toFun := fun p => F p.1 p.2
      continuous_toFun := hFc
      map_zero_left := fun y => by rw [hF0]; rfl
      map_one_left := fun y => by rw [hF1]; rfl }
  let A' : (ContinuousMap.id S).Homotopy (f : C(S, S)) :=
    { toFun := fun p => ι (F p.1 (ι p.2))
      continuous_toFun :=
        ι.continuous.comp (hFc.comp (continuous_fst.prodMk (ι.continuous.comp continuous_snd)))
      map_zero_left := fun y => by
        rw [hF0]
        exact hq.deck_deck ι.continuous hι hne y
      map_one_left := fun y => by
        rw [hF1, hq.deck_comm ι.continuous hι hne f g hfg]
        exact hq.deck_deck ι.continuous hι hne _ }
  let τ : Path x (f x) := A.evalAt x
  let τ' : Path x (f x) := A'.evalAt x
  have hτ' : τ' = (τ.map ι.continuous).cast hιx.symm hιfx.symm := by
    ext t
    show ι (F t (ι x)) = ι (F t x)
    rw [hιx]
  -- the track of the loop of maps is central, so null
  let L : Path x x := τ.trans τ'.symm
  have hcentral : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L) ∈
      Subgroup.center (FundamentalGroup S x) := by
    rw [Subgroup.mem_center_iff]
    intro γ
    obtain ⟨c, rfl⟩ := FundamentalGroup.exists_fromPath_mk γ
    rw [← FundamentalGroup.fromPath_mk_trans, ← FundamentalGroup.fromPath_mk_trans,
      FundamentalGroup.fromPath_mk_eq_iff]
    refine (PointPush.homotopic_trans_track (A.trans A'.symm) (q := L) (fun t => ?_) c
      (gc := c) fun _ => rfl).symm
    show (τ.trans τ'.symm) t = (A.trans A'.symm) (t, x)
    rw [Path.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> rfl
  have hL := eq_one_of_mem_center_at hn hodd hq hcentral
  have hsym : Path.Homotopic.Quotient.mk ((τ.map ι.continuous).cast hιx.symm hιfx.symm) =
      Path.Homotopic.Quotient.mk τ := by
    have h1 : Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.refl x := hL
    rw [← hτ']
    rw [show Path.Homotopic.Quotient.mk L = (Path.Homotopic.Quotient.mk τ).trans
      (Path.Homotopic.Quotient.mk τ').symm from rfl] at h1
    have h2 := congrArg (fun r => r.trans (Path.Homotopic.Quotient.mk τ')) h1
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] at h2
    exact h2.symm
  obtain ⟨hfx, hnull⟩ := eq_and_mk_eq_refl_of_symmetric (⟨ι, ι.continuous⟩ : C(S, S)) hn hodd hq
    hι hne hx hfxP hιx hιfx (Path.Homotopic.Quotient.mk τ) hsym
  -- so the isotopy can fix the point
  have h := isotopicThrough_fixing_of_homotopic_tracks (o := o) (G := (⊤ : Subgroup (S ≃ₜ S)))
    le_top (fun _ _ y _ => BoundarylessManifold.isInteriorPoint)
    BoundarylessManifold.isInteriorPoint
    hFc (fun _ => Subgroup.mem_top _) hF0 (F' := fun _ => 1) continuous_snd (fun _ => one_mem _) rfl
    (p := τ.cast rfl hfx.symm) (p' := Path.refl x) (fun _ => rfl) (fun _ => rfl)
    (Path.Homotopic.Quotient.exact hnull)
  rw [hF1] at h
  exact h.mono_group inf_le_right

/-- **The descended map is isotopic to the identity.** -/
theorem isotopicThrough_one_of_symmetric (hn : 5 ≤ n) (hodd : Odd n) (hq : IsBranchedOver n q)
    [PathConnectedSpace S] [LocallyPathConnectedSpace S] (o : Manifold.Orientation J S)
    {f : S ≃ₜ S} {g : OnePoint ℂ ≃ₜ OnePoint ℂ} (hfg : ∀ x, q (f x) = g (q x))
    (hg : g.IsotopicB (Homeomorph.refl _))
    (hf : IsotopicThrough (⊤ : Subgroup (S ≃ₜ S)) f 1) :
    IsotopicThrough (markedGroup n) g 1 := by
  obtain ⟨ι, hι, hne⟩ := exists_deck (by omega) hq
  obtain ⟨x, hx⟩ := hq.surjective ∞
  have hfix := isotopicThrough_fixing_of_symmetric hn hodd hq o hι hne hfg hf hx
  have hgP : g '' branchSet n = branchSet n := hq.image_branchSet f g hfg
  have hginf : g ∞ = ∞ := by
    have h := hfix.mem_left x (mem_singleton x)
    rw [← hx, ← hfg, h]
  have hgplane : g ∈ planeGroup (natPoints n) := mem_planeGroup_iff.2 ⟨hgP, hginf⟩
  obtain ⟨w, hw⟩ := exists_wordSphere_isotopic hg hgplane
  -- lift the isotopy to the word
  have h1 := (hw.mul (IsotopicThrough.refl (inv_mem hgplane))).symm
  rw [mul_inv_cancel] at h1
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 h1.symm
  choose G hGP hGK using hK
  have hGc : Continuous fun p : I × OnePoint ℂ => G p.1 p.2 := by
    simpa only [hGK] using K.continuous
  let Gr : ℝ → OnePoint ℂ ≃ₜ OnePoint ℂ := fun t => G (projIcc 0 1 zero_le_one t)
  obtain ⟨a, -, -, ha, -⟩ := exists_fiber hq
  have hGr0 : Gr 0 = 1 := Homeomorph.ext fun z => by
    simp only [Gr, projIcc_left, hGK]
    exact hK0 z
  have hproj : Continuous fun y : ℝ × OnePoint ℂ => (projIcc 0 1 zero_le_one y.1, y.2) :=
    (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  obtain ⟨L, hL, hL', hLq, hLa⟩ := exists_lift_family (G := Gr) (by omega) hq (hGc.comp hproj)
    ((continuous_symm_family hGc).comp hproj)
    (fun t => (mem_planeGroup_iff.1 (hGP _)).1) (a := a) (a' := a) ha (by rw [hGr0]; rfl)
  have hL0 : L 0 = 1 := Homeomorph.ext fun y => by
    refine congrFun (eq_of_lift_eq hq (L 0).continuous continuous_id (fun z => ?_) (fun _ => rfl)
      (a := a) (by rw [ha]; exact (basePoint n).2) hLa) y
    rw [hLq, hGr0]
    rfl
  have hLx : ∀ t, L t ∈ fixing {x} := fun t y hy => by
    rw [mem_singleton_iff.1 hy]
    refine hq.eq_of_mem (hx ▸ mem_insert _ _) ?_
    rw [hLq, hx]
    exact (mem_planeGroup.1 (hGP _)).1
  have hLiso : IsotopicThrough (fixing {x}) (L 1 * f) 1 := by
    refine IsotopicThrough.mul_one ?_ hfix
    have h := Homeomorph.isotopicThrough_of_family (G := fixing {x}) (F := fun t : I => L (t : ℝ))
      (hL.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun t => hLx _
    simp only [Icc.coe_zero, Icc.coe_one, hL0] at h
    exact h.symm
  obtain ⟨u, hu, -⟩ := exists_conj_of_fixing (by omega) hq hx w (f := L 1 * f) (a₀ := a)
    (ha₀ := ha) (hf := hLiso) (hfw := fun y => by
    show q (L 1 (f y)) = _
    rw [hLq, hfg]
    simp only [Gr, projIcc_right, hGK]
    refine (hK1 _).trans ?_
    show wordSphere w (g.symm (g (q y))) = _
    rw [g.symm_apply_apply])
  refine (hw.trans (isotopicThrough_wordSphere_one (by omega) w u hu)).mono_group fun k hk => ?_
  exact (mem_planeGroup_iff.1 hk).1

/-- **The deck transformation is not isotopic to the identity.** -/
theorem not_isotopicThrough_deck (hn : 5 ≤ n) (hodd : Odd n) (hq : IsBranchedOver n q)
    [PathConnectedSpace S] (o : Manifold.Orientation J S) {ι : S ≃ₜ S}
    (hι : ∀ x, q (ι x) = q x) (hne : (ι : S → S) ≠ id) :
    ¬ IsotopicThrough (⊤ : Subgroup (S ≃ₜ S)) ι 1 := fun h => by
  obtain ⟨x, hx⟩ := hq.surjective ∞
  obtain ⟨a, -, -, ha, -⟩ := exists_fiber hq
  have hfix := isotopicThrough_fixing_of_symmetric hn hodd hq o hι hne
    (g := (1 : OnePoint ℂ ≃ₜ OnePoint ℂ)) hι h hx
  obtain ⟨u, hu, hpar⟩ := exists_conj_of_fixing (by omega) hq hx ([] : List (Fin (n - 1) × Bool))
    (fun y => by rw [wordSphere_nil]; exact hι y) hfix ha
  have hcomm : ∀ k : Fin n, Commute u (gen k.val) := fun k => by
    have h1 := hu k
    rw [Braid.artinWordEquiv_nil, eq_mul_inv_iff_mul_eq] at h1
    simp only [toInvolutions_of] at h1
    exact h1.symm
  have hu1 : u = 1 := InvolutionProduct.eq_one_of_commute_gen_mul_gen (a := 0) (b := 1) (c := 2)
    (by omega) (by omega) (by omega)
    ((hcomm ⟨0, by omega⟩).mul_right (hcomm ⟨1, by omega⟩))
    ((hcomm ⟨1, by omega⟩).mul_right (hcomm ⟨2, by omega⟩))
  exact (basePoint n).2 (ha ▸ (hq.deck_apply_eq_self_iff ι.continuous hι hne a).1
    (hpar (by rw [hu1, map_one])))

end Surface.BirmanHilden
