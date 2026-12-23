import Canon.NumberTheory.RationalPoints.EtaleObstruction
import Canon.NumberTheory.RationalPoints.Descent.Sanity

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite NumberField
  MvPolynomial
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- `Spec A` as an object of `Over (Spec R)`. -/
local notation "𝒮[" R ", " A "]" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The structure morphism `Spec L ⟶ Spec k` in `Over (Spec k)`. -/
local notation "ρ[" k ", " L "]" => Over.homMk (U := 𝒮[k, L]) (V := 𝒮[k, k])
  (Spec.map (CommRingCat.ofHom (algebraMap k L))) (Eq.symm (Spec.map_comp
    (CommRingCat.ofHom (algebraMap k k)) (CommRingCat.ofHom (algebraMap k L))))

set_option quotPrecheck false in
/-- `Spec φ : Spec B ⟶ Spec A` over `Spec R`, for `φ : A →ₐ[R] B`. -/
local notation "σ[" R ", " A ", " B ", " φ "]" => Over.homMk (U := 𝒮[R, B]) (V := 𝒮[R, A])
  (Spec.map (CommRingCat.ofHom (φ : A →+* B)))
  (by simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

/-- `Spec ψ ∘ Spec φ = Spec (ψ ∘ φ)` over `Spec R`. -/
theorem homMk_spec_comp_eq {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (φ : A →ₐ[R] B) (ψ : B →ₐ[R] C) :
    σ[R, B, C, ψ] ≫ σ[R, A, B, φ] = σ[R, A, C, ψ.comp φ] :=
  Over.OverMorphism.ext (by
    simp only [Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← AlgHom.comp_toRingHom])

/-- `liftₐ I f h (mk x) = f x`. -/
theorem liftₐ_mk {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] (I : Ideal A)
    (f : A →ₐ[ℚ] B) (h : ∀ a : A, a ∈ I → f a = 0) (x : A) :
    Ideal.Quotient.liftₐ I f h (Ideal.Quotient.mk I x) = f x :=
  (Ideal.Quotient.lift_mk I (f : A →+* B) h :)

section Twist

variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : Over S}

/-- The twist of `Z` by the trivial class is `Z` itself, with `univ (z, (s, g)) = z g`: the
pairs `(w, φ)` correspond to the points `v ↦ φ(v, 1)` of `Z`. -/
def RightTorsor.Twist.self (Z : RightTorsor G X) :
    Z.Twist (RightTorsor.trivial G (Over.mk (𝟙 S))) :=
  have hT : ∀ {V : Over S} (t : V ⟶ Over.mk (𝟙 S) ⊗ G) (a : V ⟶ G),
      lift t a ≫ lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G)
        ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) * snd _ G) ≫ snd _ G = (t ≫ snd _ G) * a :=
    fun t a => by simp only [lift_snd, MonObj.comp_mul, lift_fst_assoc]
  { obj := Z.obj
    proj := Z.proj
    univ := (lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act :
      Z.obj ⊗ (Over.mk (𝟙 S) ⊗ G) ⟶ Z.obj)
    univ_proj := by
      show (lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act) ≫
        Z.proj = fst Z.obj (Over.mk (𝟙 S) ⊗ G) ≫ Z.proj
      rw [Category.assoc, Z.act_proj, lift_fst_assoc]
    univ_act := fun {V} v (t : V ⟶ Over.mk (𝟙 S) ⊗ G) a => by
      show lift (lift v t ≫ lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫
          RightActObj.act) a ≫ RightActObj.act =
        lift v (lift t a ≫ lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G)
          ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) * snd _ G)) ≫
          lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act
      rw [comp_lift_assoc, lift_fst, lift_snd_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc,
        Category.assoc, hT, RightActObj.act_mul]
    existsUnique_lift := fun {W} w (φ : W ⊗ (Over.mk (𝟙 S) ⊗ G) ⟶ Z.obj)
        (hφ : φ ≫ Z.proj = fst W (Over.mk (𝟙 S) ⊗ G) ≫ w)
        (hφa : ∀ {V : Over S} (v : V ⟶ W) (t : V ⟶ Over.mk (𝟙 S) ⊗ G) (a : V ⟶ G),
          lift (lift v t ≫ φ) a ≫ RightActObj.act = lift v (lift t a ≫
            lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G) ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) *
              snd _ G)) ≫ φ) => by
      show ∃! y : W ⟶ Z.obj, y ≫ Z.proj = w ∧
        lift (fst W (Over.mk (𝟙 S) ⊗ G) ≫ y) (snd W (Over.mk (𝟙 S) ⊗ G)) ≫
          lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act = φ
      refine ⟨lift (𝟙 W) (lift (Over.mkIdTerminal.from W) (1 : W ⟶ G)) ≫ φ, ⟨?_, ?_⟩,
        fun y ⟨_, hyφ⟩ => ?_⟩
      · rw [Category.assoc, hφ, lift_fst_assoc, Category.id_comp]
      · have h := hφa (fst W (Over.mk (𝟙 S) ⊗ G))
          (fst W (Over.mk (𝟙 S) ⊗ G) ≫ lift (Over.mkIdTerminal.from W) (1 : W ⟶ G))
          (snd W (Over.mk (𝟙 S) ⊗ G) ≫ snd (Over.mk (𝟙 S)) G)
        have h1 : lift (fst W (Over.mk (𝟙 S) ⊗ G))
            (fst W (Over.mk (𝟙 S) ⊗ G) ≫ lift (Over.mkIdTerminal.from W) (1 : W ⟶ G)) =
            fst W (Over.mk (𝟙 S) ⊗ G) ≫
              lift (𝟙 W) (lift (Over.mkIdTerminal.from W) (1 : W ⟶ G)) := by
          rw [comp_lift (fst W (Over.mk (𝟙 S) ⊗ G)) (𝟙 W), Category.comp_id]
        have h2 : lift (fst W (Over.mk (𝟙 S) ⊗ G) ≫ lift (Over.mkIdTerminal.from W) (1 : W ⟶ G))
            (snd W (Over.mk (𝟙 S) ⊗ G) ≫ snd _ G) ≫ lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G)
              ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) * snd _ G) = snd W (Over.mk (𝟙 S) ⊗ G) :=
          CartesianMonoidalCategory.hom_ext _ _ (Over.mkIdTerminal.hom_ext _ _) (by
            rw [Category.assoc, hT, Category.assoc, lift_snd, MonObj.comp_one, one_mul])
        rw [h1, h2, lift_fst_snd, Category.id_comp] at h
        refine Eq.trans ?_ h
        simp only [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.assoc]
      · rw [← hyφ]
        simp only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
          Category.id_comp, RightActObj.act_one] }

/-- The twist by the trivial class exists: `Z` itself, with `univ (z, (s, g)) = z g`, built here
in the proof (not through `RightTorsor.Twist.self`). Catches a universal property over all maps
`φ`, equivariant or not: then the pairs `(w, φ)` are not the points of `Z`. -/
theorem RightTorsor.Twist.nonempty_trivial (Z : RightTorsor G X) :
    Nonempty (Z.Twist (RightTorsor.trivial G (Over.mk (𝟙 S)))) := by
  refine ⟨?_⟩
  exact have hT : ∀ {V : Over S} (t : V ⟶ Over.mk (𝟙 S) ⊗ G) (a : V ⟶ G),
        lift t a ≫ lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G)
          ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) * snd _ G) ≫ snd _ G = (t ≫ snd _ G) * a :=
      fun t a => by simp only [lift_snd, MonObj.comp_mul, lift_fst_assoc]
    { obj := Z.obj
      proj := Z.proj
      univ := (lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act :
        Z.obj ⊗ (Over.mk (𝟙 S) ⊗ G) ⟶ Z.obj)
      univ_proj := by
        show (lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act) ≫
          Z.proj = fst Z.obj (Over.mk (𝟙 S) ⊗ G) ≫ Z.proj
        rw [Category.assoc, Z.act_proj, lift_fst_assoc]
      univ_act := fun {V} v (t : V ⟶ Over.mk (𝟙 S) ⊗ G) a => by
        show lift (lift v t ≫ lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫
            RightActObj.act) a ≫ RightActObj.act =
          lift v (lift t a ≫ lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G)
            ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) * snd _ G)) ≫
            lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act
        rw [comp_lift_assoc, lift_fst, lift_snd_assoc, comp_lift_assoc, lift_fst, lift_snd_assoc,
          Category.assoc, hT, RightActObj.act_mul]
      existsUnique_lift := fun {W} w (φ : W ⊗ (Over.mk (𝟙 S) ⊗ G) ⟶ Z.obj)
          (hφ : φ ≫ Z.proj = fst W (Over.mk (𝟙 S) ⊗ G) ≫ w)
          (hφa : ∀ {V : Over S} (v : V ⟶ W) (t : V ⟶ Over.mk (𝟙 S) ⊗ G) (a : V ⟶ G),
            lift (lift v t ≫ φ) a ≫ RightActObj.act = lift v (lift t a ≫
              lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G) ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) *
                snd _ G)) ≫ φ) => by
        show ∃! y : W ⟶ Z.obj, y ≫ Z.proj = w ∧
          lift (fst W (Over.mk (𝟙 S) ⊗ G) ≫ y) (snd W (Over.mk (𝟙 S) ⊗ G)) ≫
            lift (fst Z.obj (Over.mk (𝟙 S) ⊗ G)) (snd _ _ ≫ snd _ G) ≫ RightActObj.act = φ
        refine ⟨lift (𝟙 W) (lift (Over.mkIdTerminal.from W) (1 : W ⟶ G)) ≫ φ, ⟨?_, ?_⟩,
          fun y ⟨_, hyφ⟩ => ?_⟩
        · rw [Category.assoc, hφ, lift_fst_assoc, Category.id_comp]
        · have h := hφa (fst W (Over.mk (𝟙 S) ⊗ G))
            (fst W (Over.mk (𝟙 S) ⊗ G) ≫ lift (Over.mkIdTerminal.from W) (1 : W ⟶ G))
            (snd W (Over.mk (𝟙 S) ⊗ G) ≫ snd (Over.mk (𝟙 S)) G)
          have h1 : lift (fst W (Over.mk (𝟙 S) ⊗ G))
              (fst W (Over.mk (𝟙 S) ⊗ G) ≫ lift (Over.mkIdTerminal.from W) (1 : W ⟶ G)) =
              fst W (Over.mk (𝟙 S) ⊗ G) ≫
                lift (𝟙 W) (lift (Over.mkIdTerminal.from W) (1 : W ⟶ G)) := by
            rw [comp_lift (fst W (Over.mk (𝟙 S) ⊗ G)) (𝟙 W), Category.comp_id]
          have h2 : lift (fst W (Over.mk (𝟙 S) ⊗ G) ≫ lift (Over.mkIdTerminal.from W) (1 : W ⟶ G))
              (snd W (Over.mk (𝟙 S) ⊗ G) ≫ snd _ G) ≫ lift (fst _ G ≫ fst (Over.mk (𝟙 S)) G)
                ((fst _ G ≫ snd (Over.mk (𝟙 S)) G) * snd _ G) = snd W (Over.mk (𝟙 S) ⊗ G) :=
            CartesianMonoidalCategory.hom_ext _ _ (Over.mkIdTerminal.hom_ext _ _) (by
              rw [Category.assoc, hT, Category.assoc, lift_snd, MonObj.comp_one, one_mul])
          rw [h1, h2, lift_fst_snd, Category.id_comp] at h
          refine Eq.trans ?_ h
          simp only [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.assoc]
        · rw [← hyφ]
          simp only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd,
            Category.id_comp, RightActObj.act_one] }

/-- Twists are unique up to isomorphism over `X` compatible with `univ`: the universal property
gives maps `W₁ → W₂ → W₁` whose composites are the identities. Catches a universal property
over all maps `φ`, equivariant or not: `univ` itself is then not a valid `φ` argument. -/
theorem RightTorsor.Twist.exists_iso {Z : RightTorsor G X} {T : RightTorsor G (Over.mk (𝟙 S))}
    (W₁ W₂ : Z.Twist T) : ∃ e : W₁.obj ≅ W₂.obj, e.hom ≫ W₂.proj = W₁.proj ∧
      lift (fst W₁.obj T.obj ≫ e.hom) (snd W₁.obj T.obj) ≫ W₂.univ = W₁.univ := by
  have key : ∀ A B : Z.Twist T, ∃! y : A.obj ⟶ B.obj, y ≫ B.proj = A.proj ∧
      lift (fst A.obj T.obj ≫ y) (snd A.obj T.obj) ≫ B.univ = A.univ := fun A B =>
    B.existsUnique_lift A.proj A.univ A.univ_proj fun v t a => A.univ_act v t a
  have hcomp : ∀ {A B C : Over S} (f : A ⟶ B) (g : B ⟶ C),
      lift (fst A T.obj ≫ f ≫ g) (snd A T.obj) =
        lift (fst A T.obj ≫ f) (snd A T.obj) ≫ lift (fst B T.obj ≫ g) (snd B T.obj) :=
    fun f g => by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [lift_fst, lift_snd, Category.assoc, lift_fst_assoc]
  have hid : ∀ (A : Z.Twist T) (h : A.obj ⟶ A.obj), h ≫ A.proj = A.proj →
      lift (fst A.obj T.obj ≫ h) (snd A.obj T.obj) ≫ A.univ = A.univ → h = 𝟙 _ :=
    fun A h h1 h2 => (key A A).unique ⟨h1, h2⟩
      ⟨Category.id_comp _, by rw [Category.comp_id, lift_fst_snd, Category.id_comp]⟩
  obtain ⟨f, ⟨hf1, hf2⟩, -⟩ := key W₁ W₂
  obtain ⟨g, ⟨hg1, hg2⟩, -⟩ := key W₂ W₁
  refine ⟨⟨f, g, hid W₁ (f ≫ g) ?_ ?_, hid W₂ (g ≫ f) ?_ ?_⟩, hf1, hf2⟩
  · rw [Category.assoc, hg1, hf1]
  · rw [hcomp, Category.assoc, hg2, hf2]
  · rw [Category.assoc, hf1, hg1]
  · rw [hcomp, Category.assoc, hf2, hg2]

/-- Model at a non-trivial class: for any `G`-torsor `T` over the base (of any class `[T]`) and
`X` with a map `σ : X → T`, the twist of the trivial torsor `X ×_S G` by `[T]` is `X ×_S T`,
with `univ((x, t₀), t) = (x, δ(t₀, t))` for the division map `δ` of `T` (`t₀ δ(t₀, t) = t`).
A `W`-point over `w : W → X` is `t₀ = σ(w) ψ(σ(w))⁻¹`, where `φ = (w, ψ)`. -/
theorem RightTorsor.Twist.nonempty_trivial_of_hom (T : RightTorsor G (Over.mk (𝟙 S)))
    (σ : X ⟶ T.obj) : Nonempty ((RightTorsor.trivial G X).Twist T) := by
  obtain ⟨δ, hδ, -⟩ := T.existsUnique_act (fst T.obj T.obj) (snd T.obj T.obj)
    (Over.mkIdTerminal.hom_ext _ _)
  have hD' : ∀ {V : Over S} (t₀ t : V ⟶ T.obj), lift t₀ (lift t₀ t ≫ δ) ≫ RightActObj.act = t :=
    fun t₀ t => by
      simpa only [comp_lift_assoc, lift_fst, lift_snd] using congrArg (lift t₀ t ≫ ·) hδ
  have hD : ∀ {V : Over S} (t₀ t : V ⟶ T.obj) (g : V ⟶ G),
      lift t₀ g ≫ RightActObj.act = t → lift t₀ t ≫ δ = g := fun t₀ t g h =>
    (T.existsUnique_act t₀ t (Over.mkIdTerminal.hom_ext _ _)).unique (hD' t₀ t) h
  refine ⟨{ obj := X ⊗ T.obj
            proj := fst X T.obj
            univ := (lift (fst _ _ ≫ fst X T.obj) (lift (fst _ _ ≫ snd X T.obj) (snd _ _) ≫ δ) :
              (X ⊗ T.obj) ⊗ T.obj ⟶ X ⊗ G)
            univ_proj := lift_fst _ _
            univ_act := fun {V} v t a => ?_
            existsUnique_lift := fun {W} w (φ : W ⊗ T.obj ⟶ X ⊗ G) hφ hφa => ?_ }⟩
  · show lift (lift v t ≫ lift (fst _ _ ≫ fst X T.obj)
        (lift (fst _ _ ≫ snd X T.obj) (snd _ _) ≫ δ)) a ≫
        lift (fst _ G ≫ fst X G) ((fst _ G ≫ snd X G) * snd _ G) =
      lift v (lift t a ≫ RightActObj.act) ≫ lift (fst _ _ ≫ fst X T.obj)
        (lift (fst _ _ ≫ snd X T.obj) (snd _ _) ≫ δ)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, lift_fst_assoc]
    · simp only [lift_snd, MonObj.comp_mul, lift_fst_assoc,
        comp_lift_assoc, lift_fst, comp_lift]
      refine (hD _ _ _ ?_).symm
      rw [RightActObj.act_mul, hD']
  · have hφ' : φ ≫ fst X G = fst W T.obj ≫ w := hφ
    obtain ⟨s, -⟩ : ∃ s : W ⟶ T.obj, s = w ≫ σ := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : W ⟶ G, g = lift (𝟙 W) s ≫ φ ≫ snd X G := ⟨_, rfl⟩
    have hinv : fst W T.obj ≫ g⁻¹ = (fst W T.obj ≫ g)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one])
    have hψ : φ ≫ snd X G =
        (fst W T.obj ≫ g) * (lift (fst W T.obj ≫ s) (snd W T.obj) ≫ δ) := by
      have h := hφa (fst W T.obj) (fst W T.obj ≫ s) (lift (fst W T.obj ≫ s) (snd W T.obj) ≫ δ)
      rw [hD', lift_fst_snd] at h
      have h2 : lift (lift (fst W T.obj) (fst W T.obj ≫ s) ≫ φ)
          (lift (fst W T.obj ≫ s) (snd W T.obj) ≫ δ) ≫
          lift (fst _ G ≫ fst X G) ((fst _ G ≫ snd X G) * snd _ G) = φ :=
        h.trans (Category.id_comp _)
      conv_lhs => rw [← h2]
      simp only [Category.assoc, lift_snd, MonObj.comp_mul, lift_fst_assoc, hg, comp_lift_assoc,
        Category.comp_id]
    refine ⟨lift w (lift s g⁻¹ ≫ RightActObj.act), ⟨lift_fst _ _, ?_⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
    · show lift (fst W T.obj ≫ lift w (lift s g⁻¹ ≫ RightActObj.act)) (snd W T.obj) ≫
        lift (fst _ _ ≫ fst X T.obj) (lift (fst _ _ ≫ snd X T.obj) (snd _ _) ≫ δ) = φ
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, lift_fst_assoc, hφ']
      · rw [hψ]
        simp only [lift_snd, comp_lift_assoc, lift_fst_assoc,
          lift_fst, comp_lift]
        apply hD
        rw [← RightActObj.act_mul, hinv, inv_mul_cancel_left, hD']
    · have h3 : lift (y ≫ snd X T.obj) s ≫ δ = g := by
        have h4 := congrArg (fun k => lift (𝟙 W) s ≫ k ≫ snd X G) hy2
        change lift (𝟙 W) s ≫ (lift (fst W T.obj ≫ y) (snd W T.obj) ≫
          lift (fst _ _ ≫ fst X T.obj) (lift (fst _ _ ≫ snd X T.obj) (snd _ _) ≫ δ)) ≫
            snd X G = lift (𝟙 W) s ≫ φ ≫ snd X G at h4
        rw [hg, ← h4]
        simp only [Category.assoc, lift_snd, comp_lift_assoc, comp_lift, lift_fst_assoc,
          Category.id_comp]
      have h5 := hD' (y ≫ snd X T.obj) s
      rw [h3] at h5
      apply CartesianMonoidalCategory.hom_ext
      · rw [hy1, lift_fst]
      · rw [lift_snd, ← h5, ← RightActObj.act_mul, mul_inv_cancel, RightActObj.act_one]

end Twist

section Obstruction

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

omit [NumberField K] in
/-- `PGL_1` is trivial: every point of a group scheme with a `PGL_1`-structure is `1`
(`Aut_R(M_1(R)) = 1`). Catches `GL_n` (units of `M_n`) in place of `Aut(M_n)`. -/
theorem PGLStructure.eq_one_of_one {H : Grp (Over (Spec (.of K)))} (e : PGLStructure 1 H)
    (R : Type) [CommRing R] [Algebra K R] (p : 𝒮[K, R] ⟶ H.X) : p = 1 := by
  apply (e.pointsEquiv R).injective
  rw [map_one]
  refine AlgEquiv.ext fun M => ?_
  have hM : M = algebraMap R (Matrix (Fin 1) (Fin 1) R) (M 0 0) := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.algebraMap_matrix_apply]
  rw [hM, AlgEquiv.commutes, AlgEquiv.one_apply]

end Obstruction

section Curves

/-- `Spec k` is a smooth completion of itself (the degenerate case: a point). -/
def SmoothCompletion.self (k : Type) [Field k] :
    SmoothCompletion k (Over.mk (𝟙 (Spec (.of k)))) where
  obj := Over.mk (𝟙 (Spec (.of k)))
  incl := 𝟙 _
  isOpenImmersion := show IsOpenImmersion (𝟙 _) from inferInstance
  isDominant := show IsDominant (𝟙 _) from inferInstance
  isProper := show IsProper (𝟙 _) from inferInstance
  smooth := show Smooth (𝟙 _) from inferInstance

/-- The degenerate smooth completion at `k = ℚ`: the point `Spec ℚ` completing itself. -/
def SmoothCompletion.selfRat : SmoothCompletion ℚ (Over.mk (𝟙 (Spec (.of ℚ)))) :=
  SmoothCompletion.self ℚ

/-- A smooth completion of the empty scheme is empty (`U` is dense). Catches a completion that
does not require `U` to be dense. -/
theorem SmoothCompletion.isEmpty {k : Type} [Field k] {U : Over (Spec (.of k))} [IsEmpty U.left]
    (Y : SmoothCompletion k U) : IsEmpty Y.obj.left :=
  ⟨fun x => (Y.isDominant.denseRange.nonempty_iff.2 ⟨x⟩).elim isEmptyElim⟩

namespace PoonenGenusTwoExample

/-- The unit `2 ∈ ℚˣ`. -/
abbrev two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The rational point `(x, y) = (1, 2)` of `U`. -/
def pointU : CoordRingU →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ (aeval ![1, 2]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    norm_num

/-- The rational point `(x, y, w, t) = (1, 2, 1, 1/2)` of the smooth model of `Z_2`. -/
def pointZ : CoordRingZ two →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ (aeval ![1, 2, 1, 1 / 2]) fun a ha => by
    refine (RingHom.mem_ker (f := (aeval ![(1 : ℚ), 2, 1, 1 / 2] :
      MvPolynomial (Fin 4) ℚ →ₐ[ℚ] ℚ).toRingHom)).1 (Ideal.span_le.2 ?_ ha)
    rintro _ (rfl | rfl | rfl)
    · norm_num [RingHom.mem_ker]
    · norm_num [RingHom.mem_ker, Matrix.cons_val_two]
    · norm_num [RingHom.mem_ker, Matrix.cons_val_three]

/-- The rational point `(x, w) = (1, 1)` of the model of `Y_2`. -/
def pointY : CoordRingY two →ₐ[ℚ] ℚ :=
  Ideal.Quotient.liftₐ _ (aeval ![1, 1]) fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    norm_num

/-- `(1, 2) ∈ U(ℚ)`: `2² = (1 + 1)(1 + 1)`. Catches a sign change in the equation of `U`.
-/
theorem pointU_apply : pointU (Ideal.Quotient.mk _ (X 0)) = 1 ∧
    pointU (Ideal.Quotient.mk _ (X 1)) = 2 := by
  simp [pointU, Ideal.Quotient.liftₐ_apply]

/-- Non-instance: `(1, 1) ∉ U(ℚ)`, as `1 ≠ (1 + 1)(1 + 1)`. -/
theorem not_exists_pointU_one_one :
    ¬ ∃ φ : CoordRingU →ₐ[ℚ] ℚ,
      φ (Ideal.Quotient.mk _ (X 0)) = 1 ∧ φ (Ideal.Quotient.mk _ (X 1)) = 1 := by
  rintro ⟨φ, h0, h1⟩
  have h : (Ideal.Quotient.mk _ (X 1 ^ 2 - (X 0 ^ 2 + 1) * (X 0 ^ 4 + 1)) : CoordRingU) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  have h' := congrArg φ h
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_zero, h0, h1] at h'
  norm_num at h'

/-- Non-instance: the smooth model of `Z_2` has no point with `t = 0` over `(1, 2, 1)`
(`t (x⁴ + 1) = 1`). Catches the singular model without `x⁴ + 1` inverted. -/
theorem not_exists_pointZ_t_zero :
    ¬ ∃ φ : CoordRingZ two →ₐ[ℚ] ℚ,
      φ (Ideal.Quotient.mk _ (X 0)) = 1 ∧ φ (Ideal.Quotient.mk _ (X 3)) = 0 := by
  rintro ⟨φ, h0, h3⟩
  have h : (Ideal.Quotient.mk _ (X 3 * (X 0 ^ 4 + 1) - 1) : CoordRingZ two) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have h' := congrArg φ h
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_zero, h0, h3] at h'
  norm_num at h'

/-- `f_2(1, 2, 1) = (1, 2)` on coordinate rings. Catches `(x, y, w) ↦ (x, −y)`. -/
theorem coverHom_point : pointZ.comp (coverHom two) = pointU := by
  apply Ideal.Quotient.algHom_ext
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      coverHom, pointZ, pointU,
      liftₐ_mk, aeval_X, Matrix.cons_val_zero]
  · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      coverHom, pointZ, pointU,
      liftₐ_mk, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Agreement: `coverHom c` is `Ideal.Quotient.liftₐ` of `(x, y) ↦ (x, y)`. Catches
`(x, y, w) ↦ (x, −y)`. -/
theorem coverHom_eq_liftₐ (c : ℚˣ) :
    ∃ h, coverHom c = Ideal.Quotient.liftₐ _
      (aeval ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 1)]) h :=
  ⟨_, rfl⟩

/-- `(1, 1) ∈ Y_2(ℚ)`: `2 · 1² = 1⁴ + 1`. Catches `c` on the wrong side of the equation. -/
theorem pointY_apply : pointY (Ideal.Quotient.mk _ (X 0)) = 1 ∧
    pointY (Ideal.Quotient.mk _ (X 1)) = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [pointY, liftₐ_mk, aeval_X, Matrix.cons_val_zero]
  · simp only [pointY, liftₐ_mk, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Non-instance: `(1, 2) ∉ Y_2(ℚ)`, as `2 · 4 ≠ 2`. Catches the plane in place of `Y_c`. -/
theorem not_exists_pointY_one_two :
    ¬ ∃ φ : CoordRingY two →ₐ[ℚ] ℚ,
      φ (Ideal.Quotient.mk _ (X 0)) = 1 ∧ φ (Ideal.Quotient.mk _ (X 1)) = 2 := by
  rintro ⟨φ, h0, h1⟩
  have hr : (Ideal.Quotient.mk _ (C ((two : ℚˣ) : ℚ) * X 1 ^ 2 - (X 0 ^ 4 + 1)) :
      CoordRingY two) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
  have hψ : φ.comp (Ideal.Quotient.mkₐ ℚ _) = aeval ![(1 : ℚ), 2] :=
    MvPolynomial.algHom_ext (Fin.forall_fin_two.2
      ⟨by rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h0, aeval_X, Matrix.cons_val_zero],
        by rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, h1, aeval_X, Matrix.cons_val_one,
          Matrix.cons_val_zero]⟩)
  have h := AlgHom.congr_fun hψ (C ((two : ℚˣ) : ℚ) * X 1 ^ 2 - (X 0 ^ 4 + 1))
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hr, map_zero] at h
  norm_num at h

/-- `π_2(1, 2, 1) = (1, 1)` on coordinate rings. Catches `(x, y, w) ↦ (x, −w)`. -/
theorem quotHom_point : pointZ.comp (quotHom two) = pointY := by
  apply Ideal.Quotient.algHom_ext
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      quotHom, pointZ, pointY,
      liftₐ_mk, aeval_X, Matrix.cons_val_zero]
  · simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      quotHom, pointZ, pointY,
      liftₐ_mk, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]

/-- Agreement: `quotHom c` is `Ideal.Quotient.liftₐ` of `(x, w) ↦ (x, w)`. Catches
`(x, y, w) ↦ (x, −w)`. -/
theorem quotHom_eq_liftₐ (c : ℚˣ) :
    ∃ h, quotHom c = Ideal.Quotient.liftₐ _
      (aeval ![Ideal.Quotient.mk _ (X 0), Ideal.Quotient.mk _ (X 2)]) h :=
  ⟨_, rfl⟩

/-- `f_2` sends the point `(1, 2, 1)` of `Z_2` to the point `(1, 2)` of `X`. Catches a cover map
not required to extend `(x, y, w) ↦ (x, y)`. -/
theorem CurveZ.cover_point {X : SmoothCompletion ℚ 𝒮[ℚ, CoordRingU]}
    (Z : CurveZ two X) :
    (σ[ℚ, CoordRingZ two, ℚ, pointZ] ≫ Z.incl) ≫ Z.cover =
      σ[ℚ, CoordRingU, ℚ, pointU] ≫ X.incl := by
  rw [Category.assoc, Z.incl_cover, ← Category.assoc, homMk_spec_comp_eq]
  exact congrArg (· ≫ X.incl)
    (Over.OverMorphism.ext (by simp only [Over.homMk_left, coverHom_point]))

/-- `π_2` sends the point `(1, 2, 1)` of `Z_2` to the point `(1, 1)` of `Y_2`. Catches a
quotient map not required to extend `(x, y, w) ↦ (x, w)`. -/
theorem CurveZ.CurveY.quot_point {X : SmoothCompletion ℚ 𝒮[ℚ, CoordRingU]}
    {Z : CurveZ two X} (Y : Z.CurveY) :
    (σ[ℚ, CoordRingZ two, ℚ, pointZ] ≫ Z.incl) ≫ Y.quot =
      σ[ℚ, CoordRingY two, ℚ, pointY] ≫ Y.incl := by
  rw [Category.assoc, Y.incl_quot, ← Category.assoc, homMk_spec_comp_eq]
  exact congrArg (· ≫ Y.incl)
    (Over.OverMorphism.ext (by simp only [Over.homMk_left, quotHom_point]))

/-- `f_c` is determined by the inclusion: a morphism `Z_c → X` extending `(x, y, w) ↦ (x, y)` is
`Z.cover` (`X` is proper, hence separated; `U_c` is dense in `Z_c`). `Z_c` is smooth over `ℚ`,
hence reduced; Mathlib lacks the result needed to deduce this, so reducedness is taken as the
hypothesis `[IsReduced Z.obj.left]`.
Catches a cover map not required to extend `(x, y, w) ↦ (x, y)`. -/
theorem CurveZ.cover_unique {c : ℚˣ} {X : SmoothCompletion ℚ 𝒮[ℚ, CoordRingU]} (Z : CurveZ c X)
    [IsReduced Z.obj.left] (g : Z.obj ⟶ X.obj)
    (hg : Z.incl ≫ g = σ[ℚ, CoordRingU, CoordRingZ c, coverHom c] ≫ X.incl) : g = Z.cover := by
  have := X.isProper
  have := Z.isDominant
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated X.obj.hom
    ((Over.w g).trans (Over.w Z.cover).symm) Z.incl.left
    (by rw [← Over.comp_left, ← Over.comp_left, hg, Z.incl_cover]))

/-- `π_c` is determined by the inclusion: a morphism `Z_c → Y_c` extending `(x, y, w) ↦ (x, w)`
is `Y.quot` (`Y_c` is proper, hence separated; `U_c` is dense in `Z_c`; reducedness of `Z_c` as
in `CurveZ.cover_unique`). Catches a quotient map not required to extend `(x, y, w) ↦ (x, w)`. -/
theorem CurveZ.CurveY.quot_unique {c : ℚˣ} {X : SmoothCompletion ℚ 𝒮[ℚ, CoordRingU]}
    {Z : CurveZ c X} (Y : Z.CurveY) [IsReduced Z.obj.left] (g : Z.obj ⟶ Y.obj)
    (hg : Z.incl ≫ g = σ[ℚ, CoordRingY c, CoordRingZ c, quotHom c] ≫ Y.incl) :
    g = Y.quot := by
  have := Y.isProper
  have := Z.isDominant
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated Y.obj.hom
    ((Over.w g).trans (Over.w Y.quot).symm) Z.incl.left
    (by rw [← Over.comp_left, ← Over.comp_left, hg, Y.incl_quot]))

end PoonenGenusTwoExample

end Curves

end AlgebraicGeometry.Scheme

end
