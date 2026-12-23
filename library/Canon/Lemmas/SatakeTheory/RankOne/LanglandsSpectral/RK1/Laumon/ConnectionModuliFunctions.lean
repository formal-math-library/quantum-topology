import Canon.Lemmas.ClassicalLanglands.Connection.ChartDerivatives
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.TangentTriviality

/-!
# The moduli of connections has only constant functions

Let `(B, P)` be dual to an abelian variety `A` over an algebraically closed field of
characteristic zero and `V` represent, over `B`, the connections on the pullbacks of `P`. The
universal vector extension `V` is anti-affine: its global functions are the scalars. For the
derivatives of `P` over an affine cover of `B` give coordinates on the parts of `V`, and no
combination of the differences of these derivatives is a coboundary.

See more: Laumon, *Transformation de Fourier généralisée*, proof of Theorem 3.2.1; Brion,
*Anti-affine algebraic groups*, Proposition 2.3.

## Main results

* `LanglandsSpectral.RankOne.surjective_appTop_connectionModuli`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry ClassicalLanglands Limits

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open _root_.LanglandsSpectral.RankOne

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [IsCommMonObj A]
  [GrpObj B] [IsAbelianVariety B]

-- the products are slow to unify

set_option maxHeartbeats 1000000 in
-- the products are slow to unify
/-- **The moduli of connections on the Poincaré bundle has only constant functions.** -/
theorem surjective_appTop_connectionModuli {Pd : RigidifiedLineBundle η[A] B}
    (hPd : IsDualAbelianVariety A B Pd) (hlaw : Pd.IsTensorLaw) (F : InvariantFrame A)
    {V : Over B.left} (e₀ : (connectionFunctor F Pd.bundle.2).RepresentableBy V) :
    Function.Surjective
      (((Over.map B.hom).obj V).hom.appTop : _ → Γ(((Over.map B.hom).obj V).left, ⊤)) := by
  have := IsAbelianVariety.smooth A
  have := IsAbelianVariety.isIntegral B
  have : CompactSpace B.left := QuasiCompact.compactSpace_of_compactSpace B.hom
  have : B.left.IsSeparated := ⟨by rw [← terminal.comp_from B.hom]; infer_instance⟩
  choose W hW hbW hsec using exists_commuting_derivatives_chart F (isUnit_iff_ne_zero.2 two_ne_zero)
    Pd.bundle.2 ⟨Pd.rigidification⟩ hPd.hasPicZeroFibres
  obtain ⟨T₀, hT₀⟩ := isCompact_univ.elim_finite_subcover (fun b => (W b : Set B.left))
    (fun b => (W b).2) fun b _ => Set.mem_iUnion.2 ⟨b, hbW b⟩
  let U : T₀ → B.left.Opens := fun b => W b.1
  have hcov : ⨆ b, U b = ⊤ := top_le_iff.1 fun x _ => by
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.1 (hT₀ (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨b, hb⟩, hxb⟩
  have hs : ∀ b : T₀, Nonempty ((connectionFunctor F Pd.bundle.2).obj (op (openOver (U b)))) :=
    fun b => let ⟨a, ha, hcomm⟩ := hsec b.1 (point (openOver (U b))) fun x => x.2
      ⟨⟨a, ha, hcomm⟩⟩
  let s := fun b => (hs b).some
  let act : ∀ Y : Over B.left, (ULift.{u} (Fin F.rank) → Γ(Y.left, ⊤)) →
      (connectionFunctor F Pd.bundle.2).obj (op Y) → (connectionFunctor F Pd.bundle.2).obj (op Y) :=
    fun Y v a => FrameDerivative.translate a fun i => v ⟨i⟩
  have hnat : ∀ {Y Z : Over B.left} (g : Y ⟶ Z) (v : ULift.{u} (Fin F.rank) → Γ(Z.left, ⊤))
      (a : (connectionFunctor F Pd.bundle.2).obj (op Z)),
      (connectionFunctor F Pd.bundle.2).map g.op (act Z v a) =
        act Y (fun i => g.left.appTop (v i)) ((connectionFunctor F Pd.bundle.2).map g.op a) :=
    fun {Y Z} g v a => restrictDerivatives_eq F Pd.bundle.2 g
      ((isPullbackDerivative_restrictDerivatives F Pd.bundle.2 g a).translate Pd.bundle.2
        fun i => v ⟨i⟩)
  have hbij : ∀ (Y : Over B.left) (a : (connectionFunctor F Pd.bundle.2).obj (op Y)),
      Function.Bijective fun v => act Y v a := fun Y a =>
    (FrameDerivative.bijective_translate (Pd.bundle.2.pullback _) a).comp
      ((Equiv.ulift.arrowCongr (Equiv.refl _)).bijective)
  have hadd : ∀ (Y : Over B.left) (v w : ULift.{u} (Fin F.rank) → Γ(Y.left, ⊤))
      (a : (connectionFunctor F Pd.bundle.2).obj (op Y)), act Y v (act Y w a) = act Y (v + w) a :=
    fun Y v w a => FrameDerivative.ext (funext fun i => funext fun O => AddMonoidHom.ext fun x =>
      by
      simp only [act, FrameDerivative.translate_apply, Pi.add_apply]
      exact (add_assoc _ _ _).trans (congrArg _ ((add_comm _ _).trans ((add_smul _ _ x).symm.trans
        (congrArg (· • x) (map_add _ _ _).symm)))))
  -- the functions on the base are the constants
  let φ : k →+* Γ(B.left, ⊤) := algebraMap k Γ(B.left, ⊤)
  have hk : ∀ a : k, φ a = B.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a) := fun a =>
    (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE (f := B.hom) (U := ⊤)) _).symm
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨y, rfl⟩ := (IsAbelianVariety.bijective_appTop B).2 x
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2 y
    exact ⟨a, hk a⟩
  intro f
  obtain ⟨a, ha⟩ := exists_eq_appTop_of_torsor e₀ act hnat hbij φ hadd hφ U (fun b => hW b.1) hcov s
    (fun t x hx => by
      obtain ⟨nabla, hnabla⟩ := exists_combined_derivative F Pd.bundle.2 U hcov s (fun i => t ⟨i⟩) x
        fun i j c hc => (hx i j (fun l => c l.down) hc).trans (congrArg _
          (Equiv.ulift.symm.sum_comp fun l => (U i ⊓ U j).ι.appTop (φ (t l)) * c l.down).symm)
      exact funext fun i =>
        congrFun (eq_zero_of_isDerivativeAlong_combined hPd hlaw F _ hnabla) i.down) f
  refine ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).inv a, ?_⟩
  rw [ha, hk a]
  rfl

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
