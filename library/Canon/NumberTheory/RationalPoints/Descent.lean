import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.NumberTheory.NumberField.AdeleRing
import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic


universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite NumberField
  IsDedekindDomain
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.Scheme

local notation "𝒮[" R ", " A "]" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

set_option quotPrecheck false in
local notation "σ[" R ", " A ", " B ", " φ "]" => Over.homMk (U := 𝒮[R, B]) (V := 𝒮[R, A])
  (Spec.map (CommRingCat.ofHom (φ : A →+* B)))
  (by simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

local notation "ρ[" k ", " L "]" => Over.homMk (U := 𝒮[k, L]) (V := 𝒮[k, k])
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) (Eq.symm (Spec.map_comp
    (CommRingCat.ofHom (algebraMap k k)) (CommRingCat.ofHom (algebraMap k L))))

section Torsor

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

structure RightTorsor (T : Over S) where
  obj : Over S
  proj : obj ⟶ T
  [rightActObj : RightActObj G obj]
  act_proj : RightActObj.act (M := G) ≫ proj = fst obj G ≫ proj
  existsUnique_act {W : Over S} (p q : W ⟶ obj) (h : p ≫ proj = q ≫ proj) :
    ∃! g : W ⟶ G, lift p g ≫ RightActObj.act = q
  generate_mem_fppfTopology : Sieve.generate (Presieve.singleton proj.left) ∈ fppfTopology T.left

attribute [instance] RightTorsor.rightActObj

variable {G} in
def RightTorsor.pullback {T T' : Over S} (P : RightTorsor G T) (g : T' ⟶ T) :
    RightTorsor G T' where
  obj := Limits.pullback P.proj g
  proj := pullback.snd P.proj g
  rightActObj :=
    { act := pullback.lift (lift (fst _ G ≫ pullback.fst P.proj g) (snd _ G) ≫ RightActObj.act)
        (fst _ G ≫ pullback.snd P.proj g)
        (by simp only [Category.assoc, P.act_proj, lift_fst_assoc, pullback.condition])
      act_one x := pullback.hom_ext
        (by
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc, RightActObj.act_one])
        (by
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc])
      act_mul x a b := pullback.hom_ext
        (by
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc, RightActObj.act_mul])
        (by
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc]) }
  act_proj := pullback.lift_snd _ _ _
  existsUnique_act p q h := by
    obtain ⟨a, ha, hu⟩ := P.existsUnique_act (p ≫ pullback.fst _ _) (q ≫ pullback.fst _ _)
      (by simp only [Category.assoc, pullback.condition, reassoc_of% h])
    refine ⟨a, pullback.hom_ext ?_ ?_, fun b hb => hu b ?_⟩
    · simpa only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
        lift_snd_assoc] using ha
    · simpa only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
        lift_snd_assoc] using h
    · rw [← hb]
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
        lift_snd_assoc]
  generate_mem_fppfTopology := by
    refine GrothendieckTopology.superset_covering _ ?_
      (GrothendieckTopology.pullback_stable _ g.left P.generate_mem_fppfTopology)
    rintro V h ⟨Y, a, b, ⟨⟩, hab⟩
    have ha : a ≫ P.obj.hom = h ≫ T'.hom := by
      simp only [← Over.w P.proj, ← Over.w g, reassoc_of% hab]
    refine ⟨_, (pullback.lift (Over.homMk (U := Over.mk (h ≫ T'.hom)) a ha)
      (Over.homMk (U := Over.mk (h ≫ T'.hom)) h rfl)
      (by ext; simpa only [Over.mk_left, Over.comp_left, Over.homMk_left] using hab)).left, _,
      Presieve.singleton.mk, ?_⟩
    rw [← Over.comp_left, pullback.lift_snd]
    rfl

def TorsorClass (T : Over S) : Type (u + 1) :=
  Quot fun P Q : RightTorsor G T => ∃ e : P.obj ⟶ Q.obj, e ≫ Q.proj = P.proj ∧
    ∀ {W : Over S} (x : W ⟶ P.obj) (a : W ⟶ G),
      lift x a ≫ RightActObj.act ≫ e = lift (x ≫ e) a ≫ RightActObj.act

def RightTorsor.trivial (T : Over S) : RightTorsor G T where
  obj := T ⊗ G
  proj := fst T G
  rightActObj :=
    { act := lift (fst _ G ≫ fst T G) ((fst _ G ≫ snd T G) * snd _ G)
      act_one x := by
        ext <;> simp only [comp_lift, lift_fst_assoc, MonObj.comp_mul, lift_snd, mul_one,
          lift_comp_fst_snd, Over.comp_left, Over.tensorObj_left, Over.fst_left, Over.snd_left]
      act_mul x a b := by
        ext <;> simp only [comp_lift, lift_fst_assoc, MonObj.comp_mul, lift_snd, lift_fst,
          Over.comp_left, Over.tensorObj_left, Over.fst_left, mul_assoc] }
  act_proj := lift_fst _ _
  existsUnique_act p q h := ⟨(p ≫ snd T G)⁻¹ * (q ≫ snd T G),
    by
      ext <;> simp only [comp_lift, lift_fst_assoc, h, MonObj.comp_mul, lift_snd,
        mul_inv_cancel_left, lift_comp_fst_snd, Over.comp_left, Over.tensorObj_left, Over.fst_left,
        Over.snd_left],
    fun b hb => by
      rw [← hb]
      simp only [comp_lift, lift_fst_assoc, MonObj.comp_mul, lift_snd, inv_mul_cancel_left]⟩
  generate_mem_fppfTopology := GrothendieckTopology.superset_covering _
    (fun V h _ => ⟨_, h ≫ (lift (𝟙 T) 1 : T ⟶ T ⊗ G).left, _, Presieve.singleton.mk, by
      rw [Category.assoc, ← Over.comp_left, lift_fst, Over.id_left, Category.comp_id]⟩)
    (GrothendieckTopology.top_mem _ _)

variable {G} in
def RightTorsor.toClass {T : Over S} (P : RightTorsor G T) : TorsorClass G T :=
  Quot.mk _ P

instance TorsorClass.instInhabited (T : Over S) : Inhabited (TorsorClass G T) :=
  ⟨(RightTorsor.trivial G T).toClass⟩

def torsorClassFunctor : (Over S)ᵒᵖ ⥤ Type (u + 1) where
  obj T := TorsorClass G T.unop
  map g := TypeCat.ofHom <| Quot.map (fun P => P.pullback g.unop) fun P Q ⟨e, he, ha⟩ =>
    ⟨pullback.lift (pullback.fst _ _ ≫ e) (pullback.snd _ _)
        (by delta RightTorsor.pullback; simp only [Category.assoc, he, pullback.condition]),
      pullback.lift_snd _ _ _, fun x a => pullback.hom_ext
        (by
          delta RightTorsor.pullback at x ⊢
          dsimp only [RightActObj.act] at x ⊢
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc, ha])
        (by
          delta RightTorsor.pullback at x ⊢
          dsimp only [RightActObj.act] at x ⊢
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc])⟩
  map_id T := by
    ext ⟨P⟩
    exact Quot.sound ⟨pullback.fst _ _, (pullback.condition).trans (Category.comp_id _),
      fun x a => by
        delta RightTorsor.pullback at x ⊢
        dsimp only [RightActObj.act] at x ⊢
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
          pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
          lift_snd_assoc]⟩
  map_comp f g := by
    ext ⟨P⟩
    exact (Quot.sound ⟨(pullbackLeftPullbackSndIso P.proj f.unop g.unop).hom,
      pullbackLeftPullbackSndIso_hom_snd _ _ _, fun x a => pullback.hom_ext
        (by
          delta RightTorsor.pullback at x ⊢
          dsimp only [RightActObj.act, unop_comp] at x ⊢
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc, pullbackLeftPullbackSndIso_hom_fst_assoc,
            pullbackLeftPullbackSndIso_hom_fst])
        (by
          delta RightTorsor.pullback at x ⊢
          dsimp only [RightActObj.act, unop_comp] at x ⊢
          simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, comp_lift, comp_lift_assoc, lift_fst, lift_snd, lift_fst_assoc,
            lift_snd_assoc, pullbackLeftPullbackSndIso_hom_snd_assoc,
            pullbackLeftPullbackSndIso_hom_snd])⟩).symm

end Torsor

section Unramified

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {G : Over (Spec (.of R))} [GrpObj G]

def TorsorClass.IsUnramifiedAt (τ : TorsorClass G 𝒮[R, K]) (v : HeightOneSpectrum R) : Prop :=
  ∃ σ₀ : TorsorClass G 𝒮[R, v.adicCompletionIntegers K],
    (torsorClassFunctor G).map (σ[R, v.adicCompletionIntegers K, v.adicCompletion K,
      IsScalarTower.toAlgHom R (v.adicCompletionIntegers K) (v.adicCompletion K)]).op σ₀ =
    (torsorClassFunctor G).map
      (σ[R, K, v.adicCompletion K, IsScalarTower.toAlgHom R K (v.adicCompletion K)]).op τ

def TorsorClass.IsUnramifiedOutside (τ : TorsorClass G 𝒮[R, K]) : Prop :=
  ∀ v : HeightOneSpectrum R, τ.IsUnramifiedAt v

variable (G K) in
def unramifiedTorsorClasses : Set (TorsorClass G 𝒮[R, K]) :=
  {τ | τ.IsUnramifiedOutside}

end Unramified

end AlgebraicGeometry.Scheme

end
