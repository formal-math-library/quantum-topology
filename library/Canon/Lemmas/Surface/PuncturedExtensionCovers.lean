/-
Automorphisms of the extension read in a punctured surface over those of the surface group.
-/
import Canon.Lemmas.FundamentalGroup.HomeomorphAut
import Canon.Lemmas.Surface.PunctureMarking

/-!
# The extension read in the punctured surface over the surface group

In a marking over an isomorphism `m` of `π₁(S, q)` with the surface group, the automorphism of the
extension given by a homeomorphism fixing the puncture and `q` lies over the automorphism induced
on `π₁(S, q)`.  The elements over the identity are central.
-/

open FlatConnection

noncomputable section

namespace Surface.PunctureMarking

variable {S : Type*} [TopologicalSpace S] {p : S} {q : ({p}ᶜ : Set S)} {g : ℕ}

/-- The induced map of concatenation groups on the class of a loop. -/
theorem concatMap_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y)) {x : X}
    {y : Y} (h : φ x = y) (a : Path x x) :
    FundamentalGroup.Concat.map φ h (FundamentalGroup.Concat.mk a) =
      FundamentalGroup.Concat.mk ((a.map φ.continuous).cast h.symm h.symm) := by
  refine congrArg MulOpposite.op ?_
  change FundamentalGroup.mapOfEq φ h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) = _
  rw [FundamentalGroup.mapOfEq_apply]
  simp only [FundamentalGroup.fromPath, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]

/-- The automorphism of a homeomorphism fixing `p` and `q` lies over the induced map. -/
theorem toSurfaceGroup_congr_puncturedExtensionAut
    {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}
    {m : FundamentalGroup.Concat S q ≃* PresentedGroup {FreeGroup.mk (surfaceWord g)}}
    (hl : LiesOver μ m) (F : ({p}ᶜ : Set S) ≃ₜ ({p}ᶜ : Set S)) (f : S ≃ₜ S)
    (hF : ∀ x, (F x : S) = f x) (hq : F q = q) (hq' : f q = q) (x : SurfaceGroupExtension g) :
    SurfaceGroupExtension.toSurfaceGroup g
        ((MulAut.congr μ (puncturedExtensionAut F f hF ((Path.refl q).cast hq rfl))) x) =
      m (FundamentalGroup.Concat.map (f : C(S, S)) hq'
        (m.symm (SurfaceGroupExtension.toSurfaceGroup g x))) := by
  obtain ⟨z, rfl⟩ := μ.surjective x
  induction z using QuotientGroup.induction_on with
  | _ y =>
    have hz : MulAut.congr μ (puncturedExtensionAut F f hF ((Path.refl q).cast hq rfl))
        (μ (QuotientGroup.mk y)) =
        μ (QuotientGroup.mk (F.mulAutFundamentalGroup ((Path.refl q).cast hq rfl) y)) := by
      simp only [MulAut.congr]
      exact congrArg μ (congrArg _ (μ.symm_apply_apply _))
    rw [hz, hl, hl]
    refine Eq.trans ?_ (congrArg (fun z => m (FundamentalGroup.Concat.map (f : C(S, S)) hq' z))
      (m.symm_apply_apply _).symm)
    refine congrArg m ?_
    obtain ⟨a, ha⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y.unop)
    obtain rfl : FundamentalGroup.Concat.mk a = y := by rw [FundamentalGroup.Concat.mk, ha]; rfl
    rw [Homeomorph.mulAutFundamentalGroup_concatMk, concatMap_mk, concatMap_mk]
    refine Eq.trans ?_ (concatMap_mk (f : C(S, S)) hq' _).symm
    refine Homeomorph.concatMk_eq_concatMk ?_
    refine Quotient.sound ?_
    let a' : Path q q := (a.map F.continuous).cast hq.symm hq.symm
    have h1 : (((Path.refl q).cast hq rfl).symm.trans ((a.map F.continuous).trans
        ((Path.refl q).cast hq rfl))).Homotopic a' := by
      have e : ((Path.refl q).cast hq rfl).symm.trans ((a.map F.continuous).trans
          ((Path.refl q).cast hq rfl)) = (Path.refl q).trans (a'.trans (Path.refl q)) := by
        ext t
        simp [a', Path.trans_apply]
      rw [e]
      exact ⟨(Path.Homotopy.reflTrans _).trans (Path.Homotopy.transRefl _)⟩
    have e : a'.map (inclusion p).continuous =
        (((a.map (inclusion p).continuous).cast rfl rfl).map (f : C(S, S)).continuous).cast
          hq'.symm hq'.symm := by
      ext t
      exact hF (a t)
    have h2 : (_ : Path _ _).Homotopic _ := h1.map (inclusion p)
    rw [e] at h2
    exact h2

/-- Elements over the identity of the surface group are central. -/
theorem ker_toSurfaceGroup_le_center (g : ℕ) :
    (SurfaceGroupExtension.toSurfaceGroup g).ker ≤ Subgroup.center (SurfaceGroupExtension g) := by
  let π := QuotientGroup.mk' (Subgroup.center (SurfaceGroupExtension g))
  have hrel : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (fun x => π (PresentedGroup.of (some x))) r = 1 := by
    rintro r rfl
    have h : FreeGroup.lift (fun x => π (PresentedGroup.of (some x))) =
        π.comp (freeToExtension g) :=
      FreeGroup.ext_hom _ _ fun x => by simp [freeToExtension]
    rw [h, MonoidHom.comp_apply, freeToExtension_word]
    exact (QuotientGroup.eq_one_iff _).2 (centre_mem_center g)
  have h : (PresentedGroup.toGroup hrel).comp (SurfaceGroupExtension.toSurfaceGroup g) = π := by
    refine PresentedGroup.ext fun o => ?_
    rcases o with - | x
    · simp only [MonoidHom.comp_apply, SurfaceGroupExtension.toSurfaceGroup,
        PresentedGroup.toGroup.of, Option.elim_none, map_one]
      exact ((QuotientGroup.eq_one_iff _).2 (centre_mem_center g)).symm
    · simp [SurfaceGroupExtension.toSurfaceGroup]
  intro x hx
  rw [← QuotientGroup.eq_one_iff]
  exact ((DFunLike.congr_fun h x).symm.trans (by
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one]))

end Surface.PunctureMarking
