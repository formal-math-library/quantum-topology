import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviCentre
import Canon.MainEquivalence.CocharacterAction

/-!
# A cocharacter acts on the torsors induced from its centraliser

A torus that is central in a group acts on the torsors under the group, and so on the torsors that
are induced from them.

## Main results

* `MainEquivalence.exists_torsorAction`: central tori act on induced torsors.
* `MainEquivalence.exists_familyAction`: central tori act on induced families.
* `MainEquivalence.exists_actsThrough`: a cocharacter acts on the torsors induced from its
  centraliser.
-/

noncomputable section

open ClassicalLanglands.BunG HopfAlgebra LanglandsSpectral SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace MainEquivalence

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {π : H →ₐc[k] L} {S : Type u} [CommRing S] [Algebra k S] {T : AffineTorsor k H S}
  {V : AffineTorsor k L S}

/-- Locally a point of an induced torsor is a translate of a point of its reduction. -/
theorem exists_comp_eq_act (r : HomAlong π (AlgHom.id k S) T V) {B : Type u} [CommRing B]
    [Algebra k B] (x : T.A →ₐ[k] B) :
    ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra k B') (φ : B →ₐ[k] B') (y : V.A →ₐ[k] B')
      (g : Points k H B'), Function.Injective φ ∧ φ.comp x = T.act (y.comp r.toAlgHom) g := by
  let _ : Algebra S B := (x.comp (IsScalarTower.toAlgHom k S T.A)).toAlgebra
  have : IsScalarTower k S B := .of_algebraMap_eq fun a =>
    ((x.comp (IsScalarTower.toAlgHom k S T.A)).commutes a).symm
  have := V.isTorsor.faithfullyFlat
  let φ : B →ₐ[k] B ⊗[S] V.A := (Algebra.TensorProduct.includeLeft (S := k))
  let y : V.A →ₐ[k] B ⊗[S] V.A :=
    (Algebra.TensorProduct.includeRight : V.A →ₐ[S] B ⊗[S] V.A).restrictScalars k
  obtain ⟨g, hg, -⟩ := T.existsUnique_act_eq (y.comp r.toAlgHom) (φ.comp x) fun a => by
    rw [AlgHom.comp_apply, r.map_algebraMap]
    exact (Algebra.TensorProduct.algebraMap_apply' a).symm
  exact ⟨_, _, _, φ, y, g, FaithfulSMul.algebraMap_injective B (B ⊗[S] V.A), hg.symm⟩

variable {Λ : Type u} [AddCommGroup Λ] (ζ : L →ₐc[k] AddMonoidAlgebra k Λ)

/-- The action of a central torus on the functions on an induced torsor. -/
theorem exists_coaction {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k}
    (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    (hζ : ∀ {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B),
      IsCentralPoint (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t))
    (r : HomAlong π (AlgHom.id k S) T V) :
    ∃ δ : T.A →ₐ[k] AddMonoidAlgebra T.A Λ, ∀ {B : Type u} [CommRing B] [Algebra k B]
      (t : Multiplicative Λ →* B) (y : V.A →ₐ[k] B) (g : Points k H B),
        (AddMonoidAlgebra.liftNCAlgHom (T.act (y.comp r.toAlgHom) g) t
          fun _ _ => Commute.all _ _).comp δ = T.act (y.comp r.toAlgHom)
            (Points.comap π (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t) * g) := by
  let ψ : S →ₐ[k] AddMonoidAlgebra S Λ := AddMonoidAlgebra.singleZeroAlgHom
  let f := T.baseChangeHom ψ
  let e := V.baseChangeHom ψ
  obtain ⟨r', hr', -⟩ := HomAlong.existsUnique_extend f (χ := AlgHom.id k _) (χ' := ψ)
    (fun _ => rfl) (r.homComp e fun _ => rfl)
  replace hr' : r'.toAlgHom.comp f.toAlgHom = e.toAlgHom.comp r.toAlgHom := hr'
  let z := torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) (AddMonoidAlgebra.of S Λ)
  let a : AffineTorsor.Hom (AlgHom.id k _) (V.baseChange ψ) (V.baseChange ψ) :=
    ⟨(V.baseChange ψ).act (AlgHom.id k _) (pointsMap k L (IsScalarTower.toAlgHom k _ _) z),
      (hζ _).isEquivariant_act _ (AlgHom.id k _), AffineTorsor.act_algebraMap _ _ _⟩
  obtain ⟨h, hh, -⟩ := r.existsUnique_map hσ hc hμ htop r' (a.comp e (χ := ψ) fun _ => rfl)
  replace hh : r'.toAlgHom.comp h.toAlgHom = (a.toAlgHom.comp e.toAlgHom).comp r.toAlgHom := hh
  let ρ : AddMonoidAlgebra S Λ →ₐ[k] AddMonoidAlgebra T.A Λ := AddMonoidAlgebra.liftNCAlgHom
    (AddMonoidAlgebra.singleZeroAlgHom.comp (IsScalarTower.toAlgHom k S T.A))
    (AddMonoidAlgebra.of T.A Λ) fun _ _ => Commute.all _ _
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := f.existsUnique_algHom AddMonoidAlgebra.singleZeroAlgHom ρ
    fun b => by simp [ρ, ψ]
  refine ⟨q.comp h.toAlgHom, fun {B} _ _ t y g => ?_⟩
  obtain ⟨Y, ⟨hY, hY'⟩, -⟩ := e.existsUnique_algHom y (AddMonoidAlgebra.liftNCAlgHom
    (y.comp (IsScalarTower.toAlgHom k S V.A)) t fun _ _ => Commute.all _ _) fun b => by simp [ψ]
  have h₁ : (AddMonoidAlgebra.liftNCAlgHom (T.act (y.comp r.toAlgHom) g) t
      fun _ _ => Commute.all _ _).comp q = (T.baseChange ψ).act (Y.comp r'.toAlgHom) g := by
    refine f.algHom_ext (fun x => ?_) fun b => ?_
    · have h₂ : ((T.baseChange ψ).act (Y.comp r'.toAlgHom) g).comp f.toAlgHom =
          T.act (y.comp r.toAlgHom) g := by
        refine (T.isAlgebraCoaction.act_comp_of_isEquivariant _ f.isEquivariant _ _).trans ?_
        rw [AlgHom.comp_assoc, hr', ← AlgHom.comp_assoc, hY]
        rfl
      refine Eq.trans ?_ (DFunLike.congr_fun h₂ x).symm
      rw [AlgHom.comp_apply, show q (f.toAlgHom x) = _ from DFunLike.congr_fun hq x]
      simp
    · have h₂ : (AddMonoidAlgebra.liftNCAlgHom (T.act (y.comp r.toAlgHom) g) t
          fun _ _ => Commute.all _ _).comp ρ = AddMonoidAlgebra.liftNCAlgHom
            (y.comp (IsScalarTower.toAlgHom k S V.A)) t fun _ _ => Commute.all _ _ := by
        refine AddMonoidAlgebra.algHom_ext' ?_ ?_
        · ext x
          simp [ρ]
        · ext x
          simp [ρ, AffineTorsor.act_algebraMap, r.map_algebraMap]
      rw [AffineTorsor.act_algebraMap, AlgHom.comp_apply, AlgHom.comp_apply, r'.map_algebraMap,
        show q (algebraMap _ _ b) = _ from DFunLike.congr_fun hq' b]
      exact (DFunLike.congr_fun h₂ b).trans (DFunLike.congr_fun hY' b).symm
  have h₂ : Y.comp a.toAlgHom = (V.baseChange ψ).act Y
      (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t) := by
    refine (AffineTorsor.comp_act _ _ _ _).trans ?_
    rw [pointsMap_torusPoint, pointsMap_torusPoint]
    congr 2
    ext x
    exact (DFunLike.congr_fun hY' _).trans (by simp)
  have h₃ : ((V.baseChange ψ).act Y (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t)).comp
      e.toAlgHom = V.act y (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t) := by
    refine (V.isAlgebraCoaction.act_comp_of_isEquivariant _ e.isEquivariant _ _).trans ?_
    rw [hY]
    rfl
  have h₄ : ((T.baseChange ψ).act (Y.comp r'.toAlgHom) g).comp h.toAlgHom =
      T.act ((Y.comp r'.toAlgHom).comp h.toAlgHom) g :=
    T.isAlgebraCoaction.act_comp_of_isEquivariant _ h.isEquivariant _ _
  rw [← AlgHom.comp_assoc, h₁, h₄, AlgHom.comp_assoc, hh, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
    h₂, h₃, r.act_comp, T.act_mul]

/-- **A central torus acts on the induced torsors**: at the points of the reduction by translations.
-/
theorem exists_torsorAction {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
    {μ : H →ₗ[k] k} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    (hζ : ∀ {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B),
      IsCentralPoint (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t))
    (r : HomAlong π (AlgHom.id k S) T V) :
    ∃ W : TorsorAction T Λ, ∀ {B : Type u} [CommRing B] [Algebra k B]
      (t : Multiplicative Λ →* B) (y : V.A →ₐ[k] B) (g : Points k H B),
        W.act t (T.act (y.comp r.toAlgHom) g) = T.act (y.comp r.toAlgHom)
          (Points.comap π (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t) * g) := by
  obtain ⟨δ, hδ⟩ := exists_coaction ζ hσ hc hμ htop hζ r
  let a {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B) (x : T.A →ₐ[k] B) :
      T.A →ₐ[k] B := (AddMonoidAlgebra.liftNCAlgHom x t fun _ _ => Commute.all _ _).comp δ
  have ha {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (φ : B →ₐ[k] B')
      (t : Multiplicative Λ →* B) (x : T.A →ₐ[k] B) :
      φ.comp (a t x) = a ((φ : B →* B').comp t) (φ.comp x) := by
    rw [← AlgHom.comp_assoc]
    congr 1
    exact AddMonoidAlgebra.algHom_ext' (by ext; simp) (by ext; simp)
  refine ⟨⟨⟨a, ha, fun {B} _ _ x => ?_, fun {B} _ _ t t' x => ?_⟩, fun {B} _ _ t x b => ?_,
    fun {B} _ _ t x g => ?_⟩, fun {B} _ _ => hδ⟩
  · obtain ⟨B', _, _, φ, y, h, hφ, hx⟩ := exists_comp_eq_act r x
    refine (AlgHom.cancel_left hφ).1 ?_
    rw [ha, hx, MonoidHom.comp_one]
    refine (hδ _ y h).trans ?_
    rw [torusPoint_one, map_one, one_mul]
  · obtain ⟨B', _, _, φ, y, h, hφ, hx⟩ := exists_comp_eq_act r x
    refine (AlgHom.cancel_left hφ).1 ?_
    rw [ha, ha, ha, hx, MonoidHom.comp_mul]
    refine (hδ _ y h).trans (Eq.trans ?_ (congrArg (a _) (hδ _ y h)).symm)
    refine Eq.trans ?_ (hδ _ y _).symm
    rw [torusPoint_mul, map_mul, mul_assoc]
  · obtain ⟨B', _, _, φ, y, h, hφ, hx⟩ := exists_comp_eq_act r x
    refine hφ ?_
    refine (DFunLike.congr_fun (ha φ t x) _).trans (Eq.trans ?_ (DFunLike.congr_fun hx _).symm)
    rw [hx]
    refine (DFunLike.congr_fun (hδ _ y h) _).trans ?_
    rw [T.act_algebraMap, T.act_algebraMap]
  · obtain ⟨B', _, _, φ, y, h, hφ, hx⟩ := exists_comp_eq_act r x
    refine (AlgHom.cancel_left hφ).1 ?_
    let g' : Points k H B := Points.ofAlgHom k H g.ofConv
    change φ.comp (a t (T.act x g')) = φ.comp (T.act (a t x) g')
    rw [ha, T.comp_act, T.comp_act, ha, hx, ← T.act_mul]
    refine (hδ _ y _).trans (Eq.trans ?_ (congrArg (T.act · _) (hδ _ y h)).symm)
    rw [← T.act_mul, mul_assoc]

variable {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {V : TwoChartTorsor L C R}

/-- **A central torus acts on the induced families.** -/
theorem exists_familyAction {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
    {μ : H →ₗ[k] k} (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => c p.1 p.2) = ⊤)
    (hζ : ∀ {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B),
      IsCentralPoint (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t)) (r : FamilyAlong π T V) :
    ∃ W : FamilyAction T Λ, ∀ {B : Type u} [CommRing B] [Algebra k B]
      (t : Multiplicative Λ →* B) (y : V.P.A →ₐ[k] B) (g : Points k H B),
        W.act.act t (T.P.act (y.comp r.hom.toAlgHom) g) = T.P.act (y.comp r.hom.toAlgHom)
          (Points.comap π (torusPoint (ζ : L →ₐ[k] AddMonoidAlgebra k Λ) t) * g) := by
  obtain ⟨W₀, h₀⟩ := exists_torsorAction ζ hσ hc hμ htop hζ r.hom₀
  obtain ⟨W₁, h₁⟩ := exists_torsorAction ζ hσ hc hμ htop hζ r.hom₁
  obtain ⟨W, h⟩ := exists_torsorAction ζ hσ hc hμ htop hζ r.hom
  refine ⟨⟨W₀, W₁, W, fun {B} _ _ t x => ?_, fun {B} _ _ t x => ?_⟩, fun {B} _ _ => h⟩
  · obtain ⟨B', _, _, φ, y, g, hφ, hx⟩ := exists_comp_eq_act r.hom x
    have e (g : Points k H B') : (T.P.act (y.comp r.hom.toAlgHom) g).comp T.ι₀.toAlgHom =
        T.P₀.act ((y.comp V.ι₀.toAlgHom).comp r.hom₀.toAlgHom) g := by
      rw [AlgHom.comp_assoc, ← r.comm₀, ← AlgHom.comp_assoc]
      exact T.P₀.isAlgebraCoaction.act_comp_of_isEquivariant _ T.ι₀.isEquivariant _ _
    refine (AlgHom.cancel_left hφ).1 ?_
    rw [← AlgHom.comp_assoc, W.comp_act, W₀.comp_act, ← AlgHom.comp_assoc, hx, h, e, e, h₀]
  · obtain ⟨B', _, _, φ, y, g, hφ, hx⟩ := exists_comp_eq_act r.hom x
    have e (g : Points k H B') : (T.P.act (y.comp r.hom.toAlgHom) g).comp T.ι₁.toAlgHom =
        T.P₁.act ((y.comp V.ι₁.toAlgHom).comp r.hom₁.toAlgHom) g := by
      rw [AlgHom.comp_assoc, ← r.comm₁, ← AlgHom.comp_assoc]
      exact T.P₁.isAlgebraCoaction.act_comp_of_isEquivariant _ T.ι₁.isEquivariant _ _
    refine (AlgHom.cancel_left hφ).1 ?_
    rw [← AlgHom.comp_assoc, W.comp_act, W₁.comp_act, ← AlgHom.comp_assoc, hx, h, e, e, h₁]

/-- The points of a torus that come from a map of its characters. -/
theorem torusPoint_mapDomain {Λ' : Type u} [AddCommGroup Λ'] (ξ : L →ₐc[k] AddMonoidAlgebra k Λ')
    (l : Λ' →+ Λ) {B : Type u} [CommRing B] [Algebra k B] (t : Multiplicative Λ →* B) :
    torusPoint ((AddMonoidAlgebra.mapDomainBialgHom k l).comp ξ : L →ₐ[k] AddMonoidAlgebra k Λ) t =
      torusPoint (ξ : L →ₐ[k] AddMonoidAlgebra k Λ')
        (t.comp (AddMonoidHom.toMultiplicative l)) := by
  have h : (AddMonoidAlgebra.lift k B Λ t).comp
      (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k Λ' →ₐ[k] AddMonoidAlgebra k Λ) =
      AddMonoidAlgebra.lift k B Λ' (t.comp (AddMonoidHom.toMultiplicative l)) :=
    algHom_ext_single fun x => by simp
  rw [torusPoint, torusPoint, ← h]
  rfl

/-- The values of a cocharacter are central in its centraliser. -/
theorem isCentralPoint_leviTorus (ξ : H →ₐc[k] AddMonoidAlgebra k Λ) (l : Λ →+ ℤ) {B : Type u}
    [CommRing B] [Algebra k B] (t : Multiplicative (ULift.{u} ℤ) →* B) :
    IsCentralPoint (torusPoint
      (leviTorus ξ l : H ⧸ fixedIdeal (innerAction ξ) l →ₐ[k] AddMonoidAlgebra k Λ)
      (t.comp (AddMonoidHom.toMultiplicative (AddEquiv.ulift.symm.toAddMonoidHom.comp l)))) := by
  let χ : LaurentPolynomial B →ₐ[k] B := (AddMonoidAlgebra.lift B B ℤ
    (t.comp (AddMonoidHom.toMultiplicative AddEquiv.ulift.symm.toAddMonoidHom))).restrictScalars k
  have h : (χ : LaurentPolynomial B →* B).comp (cocharacterPoint l B) =
      t.comp (AddMonoidHom.toMultiplicative (AddEquiv.ulift.symm.toAddMonoidHom.comp l)) := by
    ext x
    exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  intro B' _ _ φ x
  rw [← h, ← pointsMap_torusPoint]
  exact isCentralPoint_torusPoint ξ l B B' (φ.comp χ) x

variable [CharZero k] [IsAlgClosed k] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}

/-- **The cocharacter acts on the torsors induced from its centraliser.** -/
theorem exists_actsThrough (hH : IsReductive k H) {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
    {L : TwoChartTorsor (H ⧸ fixedIdeal (innerAction P.torus) l) C k}
    (r : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) l)) T L) : ∃ W, ActsThrough r W := by
  obtain ⟨M⟩ := hH.nonempty_matrixModel
  obtain ⟨N, c, σ, hc, hσ, htop⟩ :=
    HopfAlgebra.exists_isSelfPairing_adjoin_eq_top M.isComatrix M.adjoin_eq_top
  let l' : Λ →+ ULift.{u} ℤ := AddEquiv.ulift.symm.toAddMonoidHom.comp l
  obtain ⟨W, hW⟩ := exists_familyAction ((AddMonoidAlgebra.mapDomainBialgHom k l').comp
    (leviTorus P.torus l)) hσ hc M.isIntegral htop (fun {B} _ _ t => by
      rw [torusPoint_mapDomain]
      exact isCentralPoint_leviTorus P.torus l t) r
  refine ⟨W, fun {B} _ _ t y g => (hW t y g).trans ?_⟩
  rw [torusPoint_mapDomain]
  rfl

end MainEquivalence

end
