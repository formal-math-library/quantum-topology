import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MovedFrames
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopFrames
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalBundles
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel
import Canon.Lemmas.SatakeTheory.PointWindow.ArcConjugates

/-!
# Versal points move with the point of the curve

A versal point with a frame on the disc has deformations in the directions of the frame and of the
point of the curve.  The modifications of constant class along such a deformation have values of
covectors that are given by residue forms.

## Main results

* `SatakeTheory.HeckeSlices.exists_isLoopFrame_of_jet`
* `SatakeTheory.HeckeSlices.FramedPoint.IsVersal.exists_moved`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands.CurveBridge
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData DerivedGeometry
open DerivedGeometry.ClassicalPrestack SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open scoped MonObj PowerSeries LaurentSeries

namespace SatakeTheory.HeckeSlices

section Off

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {I R A B : Type u} [Fintype I] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} (M : Modification A x P)
  {U : Over (Spec (CommRingCat.of k))} {j : U ⟶ X ⊗ (Spec (.of A)).asOver (Spec (.of k))}
  {r : U ⟶ graphsComplement (paramTuple x M.map)}
  (hr : r ≫ graphsComplementι (paramTuple x M.map) = j)
  {E : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  (e : MapOver (X ◁ algHomEquivSpec M.map) E P)

/-- The inverse image of a bundle over the parameters of a modification, off the graphs. -/
def offInverse : MapOver r (E.pullback j) (P.pullback (offToBase x M.map)) :=
  (MapOver.ofPullback P (offToBase x M.map)).lift ((MapOver.ofPullback E j).comp e) r
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hr))

theorem offInverse_fst : (offInverse M hr e).hom ≫ P.pullbackFst (offToBase x M.map) =
    E.pullbackFst j ≫ e.hom :=
  MapOver.lift_hom_fst _ _ _ _

/-- The source of a modification is the inverse image of the bundle off the graphs. -/
def offSource : MapOver j (E.pullback j) M.source :=
  (offInverse M hr e).compOver M.off hr

theorem offSource_hom : (offSource M hr e).hom = (offInverse M hr e).hom ≫ M.off.hom :=
  rfl

variable {M}

theorem comp_offSource {T : Over (Spec (CommRingCat.of k))} {t : T ⟶ (E.pullback j).tot}
    {t' : T ⟶ (P.pullback (offToBase x M.map)).tot}
    (h : t ≫ (E.pullback j).proj ≫ r = t' ≫ (P.pullback (offToBase x M.map)).proj)
    (h' : t ≫ E.pullbackFst j ≫ e.hom = t' ≫ P.pullbackFst (offToBase x M.map)) :
    t ≫ (offSource M hr e).hom = t' ≫ M.off.hom := by
  rw [offSource_hom, ← Category.assoc]
  refine congrArg (· ≫ M.off.hom) ((P.isPullback_pullbackFst (offToBase x M.map)).hom_ext ?_ ?_)
  · rw [Category.assoc, offInverse_fst, h']
  · rw [Category.assoc, (offInverse M hr e).isPullback.w, h]

/-- The sources of modifications off the graphs are natural. -/
theorem offSource_comp [IsSeparated X.hom] {M' : Modification B x P} {p : A →ₐ[k] B}
    {U' : Over (Spec (.of k))} {j' : U' ⟶ X ⊗ (Spec (.of B)).asOver (Spec (.of k))}
    {r' : U' ⟶ graphsComplement (paramTuple x M'.map)}
    (hr' : r' ≫ graphsComplementι (paramTuple x M'.map) = j')
    {E' : SchemeTorsor G (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
    (e' : MapOver (X ◁ algHomEquivSpec M'.map) E' P)
    (l : MapOver (X ◁ algHomEquivSpec p) E' E) (hl : l.hom ≫ e.hom = e'.hom)
    {o : U' ⟶ U} (ho : o ≫ j = j' ≫ X ◁ algHomEquivSpec p)
    (m : MapOver o (E'.pullback j') (E.pullback j))
    (hm : m.hom ≫ E.pullbackFst _ = E'.pullbackFst _ ≫ l.hom)
    (hp : p.comp M.map = M'.map) (n : MapOver (X ◁ algHomEquivSpec p) M'.source M.source)
    (hn : M'.off.hom ≫ n.hom = (offMap x P hp).hom ≫ M.off.hom) :
    (offSource M' hr' e').hom ≫ n.hom = m.hom ≫ (offSource M hr e).hom := by
  have h₁ : r' ≫ complementMap x hp = o ≫ r := by
    refine graphsComplement.hom_ext ?_
    rw [Category.assoc, complementMap_ι, ← Category.assoc, hr', Category.assoc, hr, ho]
  have h₂ : (offInverse M' hr' e').hom ≫ (offMap x P hp).hom = m.hom ≫ (offInverse M hr e).hom := by
    refine (P.isPullback_pullbackFst (offToBase x M.map)).hom_ext ?_ ?_
    · rw [Category.assoc, offMap_hom_fst, offInverse_fst, Category.assoc, offInverse_fst, ← hl,
        ← Category.assoc, ← hm, Category.assoc]
    · rw [Category.assoc, (offMap x P hp).isPullback.w, ← Category.assoc,
        (offInverse M' hr' e').isPullback.w, Category.assoc, h₁, Category.assoc,
        (offInverse M hr e).isPullback.w, ← Category.assoc m.hom, m.isPullback.w, Category.assoc]
  rw [offSource_hom, offSource_hom, Category.assoc, hn, ← Category.assoc, h₂, Category.assoc]

end Off

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The arc that is one does not change a frame. -/
theorem act_arcMap_one {Y : Over (Spec (CommRingCat.of k))} {A : CommAlgCat.{u} k}
    (Q : SchemeTorsor (hopfGroup k H) Y) (τ : discOver k A ⟶ Q.tot) :
    lift τ (arcMap (1 : ArcGroup k H A)) ≫ Q.act = τ := by
  have h : arcMap (A := A) (1 : ArcGroup k H A) = 1 := algHomEquivSpec_one
  rw [h, GrpObj.RightAction.act_one_point]

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}

section Frames

variable {R A : CommAlgCat.{u} k} {x : specOver R ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ specOver R)} {σ : DiscFrame hV hs hx P}
  {M : Modification A (oneTuple x) P}

/-- A frame of a modification by a loop may be changed by an arc. -/
theorem IsLoopFrame.act {g : LoopGroup k H A} {τ : discOver k A ⟶ M.source.tot}
    (h : IsLoopFrame σ M g τ) (u : ArcGroup k H A) :
    IsLoopFrame σ M (g * ArcGroup.toLoopGroup k H A u) (lift τ (arcMap u) ≫ M.source.act) where
  comp_proj := by rw [act_lift_proj, h.comp_proj]
  comp_eq := by
    rw [comp_lift_assoc, h.comp_eq, ← GrpObj.RightAction.act_mul, loopSection_mul,
      loopSection_toLoopGroup]
    rfl

/-- Frames that agree to high order differ by an arc whose conjugate by a given loop is an arc. -/
theorem DiscFrame.exists_twist_conj (σ : DiscFrame hV hs hx P) {φ : R ⟶ A}
    {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver A)}
    (e : MapOver (X ◁ algHomEquivSpec φ.hom) E P) {q : specOver A ⟶ X} {hq : ⊤ ≤ q.left ⁻¹ᵁ V}
    (hxq : algHomEquivSpec φ.hom ≫ x = q) (ν : DiscFrame hV hs hq E) {ρ : MatrixRealisation k H}
    {N : ℕ} {g : LoopGroup k H A} (hg : HasLevel ρ N g)
    (h : jetι (2 * N) A ≫ ν.hom ≫ e.hom = jetι (2 * N) A ≫ discOverMap φ ≫ σ.hom) :
    ∃ u w : ArcGroup k H A,
      ν.hom ≫ e.hom = lift (discOverMap φ ≫ σ.hom) (arcMap u) ≫ P.act ∧
        ArcGroup.toLoopGroup k H A w = g⁻¹ * ArcGroup.toLoopGroup k H A u * g := by
  obtain ⟨u, hu⟩ := σ.exists_twist e hq hxq ν
  rw [hu] at h
  obtain ⟨w, hw⟩ := hg.exists_toLoopGroup_eq_conj ((jetι_arcMap_eq_iff (A := A)).1
    (jetι_arcMap_of_act P (h.trans (congrArg (jetι (2 * N) A ≫ ·) (act_arcMap_one P _).symm))))
  exact ⟨u, w, hu, hw⟩

variable [Algebra.FinitePresentation k H] {g : LoopGroup k H A}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ specOver A)}
  (e : MapOver (X ◁ algHomEquivSpec M.map) E P) {ν : discOver k A ⟶ E.tot}
  (hν : ν ≫ E.proj = seriesDisc hV hs (le_preimage_paramTuple hx M.map))

/-- The source of a modification by a loop is glued, in any frame of the bundle that differs from
the given one by an arc. -/
def loopGlued {u : ArcGroup k H A} {τ : discOver k A ⟶ M.source.tot}
    (hτ : IsLoopFrame σ M (ArcGroup.toLoopGroup k H A u * g) τ)
    (h : ν ≫ e.hom = lift (discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom) (arcMap u) ≫ P.act) :
    LoopGlued hV hs (R := A) (le_preimage_paramTuple hx M.map) hν g where
  torsor := M.source
  off := offSource M (r := oneRelabel (paramTuple (oneTuple x) M.map ⟨⟩))
    (graphsComplementRelabel_ι (oneLabel _) _) e
  frame := τ
  frame_proj := hτ.comp_proj
  comp_off := by
    have h₁ : (pointCover (R := A) (le_preimage_paramTuple hx M.map) hV hs).puncturedFrame E hν ≫
        (offSource M (r := oneRelabel (paramTuple (oneTuple x) M.map ⟨⟩))
          (graphsComplementRelabel_ι (oneLabel _) _) e).hom =
        (lift (offFrame σ M) (puncturedDiscInclusion k A ≫ arcMap u) ≫
          (P.pullback (offToBase (oneTuple x) M.map)).act) ≫ M.off.hom := by
      refine comp_offSource _ e ?_ ?_
      · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (DiscCover.puncturedFrame_proj _ E hν)).trans
            ((act_lift_proj _ _ _).trans (offFrame_proj σ M)).symm)
      · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom)
          (IsPullback.lift_fst _ _ _ _)).trans ((Category.assoc _ _ _).trans
            ((congrArg (puncturedDiscInclusion k A ≫ ·) h).trans (Eq.symm ?_))))
        refine (act_lift_mapOver (MapOver.ofPullback P _) _ _).trans
          ((congrArg (fun t ↦ lift t _ ≫ P.act) (offFrame_fst σ M)).trans ?_)
        rw [comp_lift_assoc]
    refine (act_lift_mapOver _ _ _).trans ((congrArg (fun t ↦ lift t _ ≫ M.source.act) h₁).trans
      (Eq.trans ?_ hτ.comp_eq.symm))
    rw [act_lift_mapOver, loopSection_mul, GrpObj.RightAction.act_mul, loopSection_toLoopGroup]
    rfl

include hν in
/-- **A modification by a loop** is one in each frame that agrees with the given one to high
order. -/
theorem exists_isLoopFrame_of_jet {ρ : MatrixRealisation k H} {N : ℕ} (hg : HasLevel ρ N g)
    (hM : modificationClass σ M = loopTorsorClass k H A g) (h : jetι (2 * N) A ≫ ν ≫ e.hom =
      jetι (2 * N) A ≫ discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom) :
    ∃ (u : ArcGroup k H A) (τ : discOver k A ⟶ M.source.tot),
      IsLoopFrame σ M (ArcGroup.toLoopGroup k H A u * g) τ ∧
        ν ≫ e.hom = lift (discOverMap (CommAlgCat.ofHom M.map) ≫ σ.hom) (arcMap u) ≫ P.act := by
  obtain ⟨u, w, hu, hw⟩ := σ.exists_twist_conj (φ := CommAlgCat.ofHom M.map) e
    (hq := le_preimage_paramTuple hx M.map) rfl ⟨ν, hν⟩ hg h
  obtain ⟨τ, hτ⟩ := (exists_isLoopFrame_iff σ M).2 hM
  have h₁ := hτ.act w
  rw [hw, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h₁
  exact ⟨u, _, h₁, hu⟩

end Frames

variable [Algebra.FinitePresentation k H]

/-- **Versal points move with the point of the curve**, in the direction `v` of the frame and `a` of
the coordinate: the covectors of the modifications by a constant loop `g` have the values of the
residue form at `Ad g⁻¹ (v - a g' g⁻¹)`. -/
theorem FramedPoint.IsVersal.exists_moved [CharZero k]
    {L : StackLine (bunStack X (hopfGroup k H))} {c : FramedPoint hV hs (squareRootGerbeProj L)}
    {ρ : MatrixRealisation k H} {N : ℕ} (hc : c.IsVersal (2 * N)) {K : CommAlgCat.{u} k}
    (φ : BunPoint.algebra ((squareRootGerbeProj L).obj c.point) ⟶ K)
    (v : tangentSpace k H (K : Type u)⸨X⸩) (a : K) :
    ∃ d : BunPoint.algebra ((squareRootGerbeProj L).obj c.point) ⟶ dual K, d ≫ dualπ K = φ ∧
      ∀ {M : Modification K (oneTuple c.position)
          (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))}
        (_ : CommAlgCat.ofHom M.map = φ) {g : LoopGroup k H K} (_ : HasLevel ρ N g)
        {τ : discOver k K ⟶ M.source.tot} (hτ : IsLoopFrame c.frame M g τ)
        {M' : Modification (dual K) (oneTuple c.position)
          (BunPoint.torsor ((squareRootGerbeProj L).obj c.point))}
        (_ : CommAlgCat.ofHom M'.map = d)
        (_ : modificationClass c.frame M' = loopTorsorClass k H (dual K)
          (pointsMap k H (LaurentSeries.mapCoeffAlgHom (dualι K).hom) g))
        (hp : (dualπ K).hom.comp M'.map = M.map)
        (n : MapOver (X ◁ testHom (dualπ K)) M.source M'.source)
        (_ : M.off.hom ≫ n.hom = (offMap (oneTuple c.position) _ hp).hom ≫ M'.off.hom)
        (ξ : Covector (X := bunStack X (hopfGroup k H)) (bunPoint K M.source)),
        deformationValue ξ n = pointForm hV hs (le_preimage_paramTuple c.le_preimage M.map)
          hτ.comp_proj ξ (tangentAdjoint g⁻¹ (v - (CoarseFunctor.laurentConst K).hom a •
            velocity (LaurentSeries.derivationT k K) g)) := by
  let P := BunPoint.torsor ((squareRootGerbeProj L).obj c.point)
  have hK := le_preimage_paramTuple c.le_preimage φ.hom
  let e : MapOver (X ◁ algHomEquivSpec φ.hom) (P.pullback (X ◁ algHomEquivSpec φ.hom)) P :=
    .ofPullback P _
  obtain ⟨ν, hν, hνe⟩ : ∃ ν : discOver k K ⟶ (P.pullback (X ◁ algHomEquivSpec φ.hom)).tot,
      ν ≫ (P.pullback (X ◁ algHomEquivSpec φ.hom)).proj = seriesDisc hV hs hK ∧
        ν ≫ e.hom = discOverMap φ ≫ c.frame.hom :=
    ⟨e.isPullback.lift _ (seriesDisc hV hs hK) (c.frame.comp_proj hK rfl),
      IsPullback.lift_snd _ _ _ _, IsPullback.lift_fst _ _ _ _⟩
  obtain ⟨x', hx', E', n₀, ν', hν', hxx', hνν', key⟩ := exists_movedFrame hV hs (hx := hK) hν v a
  -- the map to the deformed bundle
  obtain ⟨⟨⟨d, e'⟩, hpos, hframe⟩, hg⟩ := hc.bundle
    (t := ⟨bunPoint (dual K) E', x', hx', ⟨ν', hν'⟩⟩)
    (t₀ := ⟨bunPoint K (P.pullback (X ◁ algHomEquivSpec φ.hom)), _, hK, ⟨ν, hν⟩⟩)
    ⟨bunHom (dualπ K) n₀, hxx', congrArg (jetι (2 * N) K ≫ ·) hνν'.symm⟩
    (fun y ↦ ⟨TrivSqZeroExt.inl y, rfl⟩)
    (fun y z hy hz ↦ (TrivSqZeroExt.kerIdeal_sq (K : Type u) K).le
      ((sq (TrivSqZeroExt.kerIdeal (K : Type u) K)).ge (Ideal.mul_mem_mul hy hz)))
    ⟨BunPoint.Hom.mk φ e, rfl, congrArg (jetι (2 * N) K ≫ ·) hνe⟩
  have he : n₀.hom ≫ e'.hom = e.hom := (congrArg (fun m ↦ (BunPoint.Hom.torsor m).hom) hg :)
  refine ⟨d, congrArg BunPoint.Hom.map hg, fun {M} hM {g} hgN {τ} hτ {M'} hM' hcls hp n hn ξ ↦ ?_⟩
  subst hM hM'
  replace hpos : paramTuple (oneTuple c.position) M'.map ⟨⟩ = x' := hpos
  subst hpos
  -- both modifications are those of the deformed bundle by the loop
  obtain ⟨u, τ', hτ', hu⟩ := exists_isLoopFrame_of_jet e' hν' (hgN.map (dualι K).hom) hcls hframe
  obtain ⟨m, -⟩ := exists_pointCover_map hV hs (le_preimage_paramTuple c.le_preimage M'.map)
    (le_preimage_paramTuple c.le_preimage M.map) (dualπ K) hxx'
  exact key g (loopGlued e hν (by rwa [map_one, one_mul]) (hνe.trans (act_arcMap_one P _).symm))
    (loopGlued e' hν' hτ' hu) ξ n (n₀.restrict m.off m.off_comp) m.off_comp
    (MapOver.restrict_hom_fst _ _ _) (offSource_comp _ _ _ _ n₀ he m.off_comp _
      (MapOver.restrict_hom_fst _ _ _) hp n hn)

end SatakeTheory.HeckeSlices

end
