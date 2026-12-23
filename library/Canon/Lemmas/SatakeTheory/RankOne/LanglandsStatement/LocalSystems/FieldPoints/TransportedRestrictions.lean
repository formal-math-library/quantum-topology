import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.Hecke.AffineRestriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ParameterNatural

/-!
# Transported maps of affine restrictions

A torsor on `X × Spec R` with a transport along pairs of points close in `X` with constant
parameter has restrictions to affine schemes.  Two affine points close over a change of parameters
give exactly one map of the restrictions that is the transport on the universal point, and these
maps compose.

## Main definitions

* `DeRhamCrystal.IsTransported`: a map of restrictions is the transport.

## Main results

* `DeRhamCrystal.exists_isTransported`, `DeRhamCrystal.IsTransported.unique`
* `DeRhamCrystal.isTransported_id`, `DeRhamCrystal.IsTransported.comp`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry
open SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor (AffineRestriction)

namespace SatakeTheory.RankOne.DeRhamCrystal

open _root_.DeRhamCrystal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {R R' R'' : CommAlgCat.{u} k} {X : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R')}
  {S S' S'' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  [CommRing S''] [Algebra k S'']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R'}
  {g : parameters R' ⟶ parameters R}
  (τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b)
  (m : SchemeTorsor.MapOver (X ◁ g) Q P)

/-- A map of restrictions over `ψ` is the transport on the universal point. -/
def IsTransported (r : AffineRestriction P j) (r' : AffineRestriction Q j') {ψ : S →ₐ[k] S'}
    (φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor) : Prop :=
  ∀ h, algHomEquivSpec φ.toAlgHom ≫ r.point =
    τ.map (r'.point ≫ m.hom)
      (algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫ algHomEquivSpec ψ ≫ j) h

variable {τ m}

/-- The universal point of the source is close to the one sent. -/
theorem isParameterClose_point {ψ : S →ₐ[k] S'}
    (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ j))
    (r' : AffineRestriction Q j') :
    IsParameterClose r'.torsor.A ((r'.point ≫ m.hom) ≫ P.proj)
      (algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫ algHomEquivSpec ψ ≫ j) := by
  rw [Category.assoc, m.isPullback.w, r'.point_proj_assoc]
  exact hc.comp _

/-- **Close points give a transported map.** -/
theorem exists_isTransported
    (hτ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) a b (h : IsParameterClose T (p ≫ P.proj) b)
      (h'), τ.map (lift p a ≫ P.act) b h' = lift (τ.map p b h) a ≫ P.act)
    (r : AffineRestriction P j) (r' : AffineRestriction Q j') {ψ : S →ₐ[k] S'}
    (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ j)) :
    ∃ φ, IsTransported τ m r r' (ψ := ψ) φ := by
  let b := algHomEquivSpec ψ ≫ j
  let l := (Q.pullback j').proj
  let f := Q.pullbackFst j' ≫ m.hom
  have hclose : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (Q.pullback j').tot),
      IsParameterClose T ((w ≫ f) ≫ P.proj) (w ≫ l ≫ b) := fun T _ _ w => by
    simp only [f, l, Category.assoc, m.isPullback.w, SchemeTorsor.pullbackFst_proj_assoc]
    obtain ⟨χ, hχ⟩ := algHomEquivSpec.surjective (w ≫ (Q.pullback j').proj)
    rw [← Category.assoc w, ← hχ, ← Category.assoc w, ← hχ]
    exact hc.comp χ
  obtain ⟨q, hq⟩ := exists_hom_affinePoints (W := (Q.pullback j').tot) (Z := P.tot)
    (fun T _ _ w => τ.map _ _ (hclose T w)) fun {T T'} _ _ _ _ χ w =>
      (τ.comp_map χ _ _ _ (by simpa using hclose T' (algHomEquivSpec χ ≫ w))).trans
        (τ.map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
  have hproj : q ≫ P.proj = l ≫ b :=
    hom_ext_affinePoints fun T _ _ w => by rw [← Category.assoc, hq, τ.map_proj]
  have hact : (Q.pullback j').act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ P.act := by
    refine hom_ext_affinePoints fun T _ _ w => ?_
    rw [← Category.assoc w (Q.pullback j').act, hq]
    have h₁ : (w ≫ (Q.pullback j').act) ≫ f =
        lift ((w ≫ fst _ _) ≫ f) (w ≫ snd _ _) ≫ P.act := by
      simp only [f, Category.assoc, SchemeTorsor.act_pullbackFst_assoc, m.act_hom, comp_lift_assoc,
        lift_fst_assoc, lift_snd]
    have h₂ : (w ≫ (Q.pullback j').act) ≫ l ≫ b = (w ≫ fst _ _) ≫ l ≫ b := by
      simp only [l, Category.assoc, reassoc_of% (Q.pullback j').act_proj]
    have h₀ := hclose T (w ≫ fst _ _)
    refine (τ.map_congr h₁ h₂ (h' := ?_)).trans ((hτ _ _ _ h₀ _).trans ?_)
    · rw [Category.assoc, P.act_proj, lift_fst_assoc]
      exact h₀
    · rw [comp_lift_assoc, ← Category.assoc w (fst _ _) q, hq]
  let e : SchemeTorsor.MapOver b (Q.pullback j') P :=
    ⟨q, SchemeTorsor.isPullback_of_equivariant q hproj hact, hact⟩
  obtain ⟨φ, hφ⟩ := r.exists_hom_of_mapOver r' e rfl
  refine ⟨φ, fun h => hφ.trans ((hq _ r'.iso.inv).trans (τ.map_congr ?_ ?_))⟩
  · exact (Category.assoc _ _ _).symm
  · rw [← Category.assoc, r'.isModel.inv_proj]

/-- Transported maps are unique. -/
theorem IsTransported.unique {r : AffineRestriction P j} {r' : AffineRestriction Q j'}
    {ψ : S →ₐ[k] S'} (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ j))
    {φ φ' : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor} (hφ : IsTransported τ m r r' φ)
    (hφ' : IsTransported τ m r r' φ') : φ = φ' :=
  r.hom_ext r' ((hφ (isParameterClose_point hc r')).trans
    (hφ' (isParameterClose_point hc r')).symm)

/-- The identity is transported. -/
theorem isTransported_id (r : AffineRestriction P j) {g : parameters R ⟶ parameters R}
    {m : SchemeTorsor.MapOver (X ◁ g) P P} (hm : m.hom = 𝟙 _) {ψ : S →ₐ[k] S}
    (hψ : ∀ s, ψ s = s) {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r.torsor}
    (hφ : φ.toAlgHom = AlgHom.id k r.torsor.A) : IsTransported τ m r r φ := by
  intro h
  have e₁ : r.point ≫ m.hom = r.point := by rw [hm, Category.comp_id]
  have e₂ : algHomEquivSpec (IsScalarTower.toAlgHom k S r.torsor.A) ≫ algHomEquivSpec ψ ≫ j =
      r.point ≫ P.proj := by
    rw [r.point_proj, show ψ = AlgHom.id k S from AlgHom.ext hψ, algHomEquivSpec_id,
      Category.id_comp]
  rw [hφ, algHomEquivSpec_id, Category.id_comp]
  exact ((τ.map_congr e₁ e₂ (h' := .refl _)).trans (τ.map_self _ _)).symm

/-- **Transported maps compose.** -/
theorem IsTransported.comp
    {W : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R'')}
    {j'' : (Spec (.of S'')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R''}
    {g' : parameters R'' ⟶ parameters R'} {g'' : parameters R'' ⟶ parameters R}
    {σ : Transport Q.proj fun T _ _ a b => IsParameterClose T a b}
    (hσ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot) b (h : IsParameterClose T (p ≫ Q.proj) b)
      (h'), τ.map (p ≫ m.hom) (b ≫ X ◁ g) h' = σ.map p b h ≫ m.hom)
    {m' : SchemeTorsor.MapOver (X ◁ g') W Q} {m'' : SchemeTorsor.MapOver (X ◁ g'') W P}
    (hm : m''.hom = m'.hom ≫ m.hom) {r : AffineRestriction P j} {r' : AffineRestriction Q j'}
    {r'' : AffineRestriction W j''} {ψ : S →ₐ[k] S'} {ψ' : S' →ₐ[k] S''} {ψ'' : S →ₐ[k] S''}
    (hψ : ∀ s, ψ'' s = ψ' (ψ s))
    (hc : IsParameterClose S' (j' ≫ X ◁ g) (algHomEquivSpec ψ ≫ j))
    (hc' : IsParameterClose S'' (j'' ≫ X ◁ g') (algHomEquivSpec ψ' ≫ j'))
    {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor}
    {φ' : HopfAlgebra.AffineTorsor.Hom ψ' r'.torsor r''.torsor}
    (hφ : IsTransported τ m r r' φ) (hφ' : IsTransported σ m' r' r'' φ') :
    IsTransported τ m'' r r'' (φ'.comp φ hψ) := by
  intro h''
  have h₁ := isParameterClose_point (m := m) hc r'
  have h₂ := isParameterClose_point (m := m') hc' r''
  rw [HopfAlgebra.AffineTorsor.Hom.comp_toAlgHom, algHomEquivSpec_comp, Category.assoc, hφ h₁,
    τ.comp_map _ _ _ h₁ (by simpa using h₁.comp φ'.toAlgHom)]
  have e₁ : algHomEquivSpec φ'.toAlgHom ≫ r'.point ≫ m.hom =
      τ.map ((r''.point ≫ m'.hom) ≫ m.hom)
        ((algHomEquivSpec (IsScalarTower.toAlgHom k S'' r''.torsor.A) ≫ algHomEquivSpec ψ' ≫ j') ≫
          X ◁ g) (h₂.map_mapOver m) := by
    rw [hσ _ _ h₂, ← hφ' h₂, Category.assoc]
  have e₂ : algHomEquivSpec φ'.toAlgHom ≫
      algHomEquivSpec (IsScalarTower.toAlgHom k S' r'.torsor.A) ≫ algHomEquivSpec ψ ≫ j =
        algHomEquivSpec (IsScalarTower.toAlgHom k S'' r''.torsor.A) ≫
          algHomEquivSpec ψ'' ≫ j := by
    rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    refine congrArg (algHomEquivSpec · ≫ j) (AlgHom.ext fun s => ?_)
    simp [φ'.map_algebraMap, hψ]
  have e₃ : (r''.point ≫ m'.hom) ≫ m.hom = r''.point ≫ m''.hom := by
    rw [hm, Category.assoc]
  refine ((τ.map_congr e₁ e₂ (h' := ?_)).trans (τ.map_map _ _ _ _ _ ?_)).trans
    (τ.map_congr e₃ rfl)
  · rw [← e₁, ← e₂]
    simpa using h₁.comp φ'.toAlgHom
  · rwa [e₃]

end SatakeTheory.RankOne.DeRhamCrystal

end
