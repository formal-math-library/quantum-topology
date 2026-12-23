import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.PairInclusions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.TripleProjection

/-!
# The projection from pairs to an iterated composite

For composites `P` of `C` and `D`, `T` of `P` and `G`, and `Q` of `D` and `G`, the projection of
triples to `T` extends to a functor on pairs of objects of `C` and `Q` which is cocontinuous in
each variable and monoidal.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅ t

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  (K : X ⥤ Y) [K.Monoidal] (Φ : Y ⥤ T) [Φ.Monoidal] {ι : Type t} {l r : ι → X}
  (θ : ∀ i, Φ.obj (K.obj (l i)) ⟶ Φ.obj (K.obj (r i)))

/-- A whiskered middle morphism of a composite, in terms of the second functor. -/
theorem whiskeredMiddle_comp (z : X) (i : ι) :
    whiskeredMiddle (K ⋙ Φ) θ z i = Φ.map (δ K z (l i)) ≫
      whiskeredMiddle (l := fun i ↦ K.obj (l i)) (r := fun i ↦ K.obj (r i)) Φ θ (K.obj z) i ≫
        Φ.map (μ K z (r i)) := by
  simp [whiskeredMiddle]

/-- A middle morphism of a composite tensored on the right, in terms of the second functor. -/
theorem whiskerRight_middle_comp (z : X) (i : ι) :
    δ (K ⋙ Φ) (l i) z ≫ (show (K ⋙ Φ).obj (l i) ⟶ (K ⋙ Φ).obj (r i) from θ i) ▷ (K ⋙ Φ).obj z ≫
        μ (K ⋙ Φ) (r i) z =
      Φ.map (δ K (l i) z) ≫ (δ Φ (K.obj (l i)) (K.obj z) ≫ θ i ▷ Φ.obj (K.obj z) ≫
        μ Φ (K.obj (r i)) (K.obj z)) ≫ Φ.map (μ K (r i) z) := by
  simp

end

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Y : Type u₂} [Category.{v₂} Y] [MonoidalCategory Y]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]
  {Z : Type u₄} [Category.{v₄} Z] [MonoidalCategory Z]
  (Φ : X × Y ⥤ T) [Φ.Monoidal]

/-- The unit comparison of a functor followed by a monoidal functor on pairs through the left
factor. -/
theorem comp_inclLeft_ε (F : Z ⥤ X) [F.Monoidal] :
    ε (F ⋙ inclLeft X Y ⋙ Φ) = ε Φ ≫ Φ.map (ε F ×ₘ 𝟙 (𝟙_ Y)) := by
  have e : ε (inclLeft X Y) ≫ (inclLeft X Y).map (ε F) = (ε F ×ₘ 𝟙 (𝟙_ Y)) :=
    Prod.ext ((congrArg (· ≫ _) (Functor.prod'_ε_fst _ _)).trans (Category.id_comp _))
      ((congrArg (· ≫ _) (Functor.prod'_ε_snd _ _)).trans (Category.id_comp _))
  refine (Functor.LaxMonoidal.comp_ε F (inclLeft X Y ⋙ Φ)).trans ?_
  refine (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_ε (inclLeft X Y) Φ)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map e)))

/-- The unit comparison of a functor followed by a monoidal functor on pairs through the right
factor. -/
theorem comp_inclRight_ε (F : Z ⥤ Y) [F.Monoidal] :
    ε (F ⋙ inclRight X Y ⋙ Φ) = ε Φ ≫ Φ.map (𝟙 (𝟙_ X) ×ₘ ε F) := by
  have e : ε (inclRight X Y) ≫ (inclRight X Y).map (ε F) = (𝟙 (𝟙_ X) ×ₘ ε F) :=
    Prod.ext ((congrArg (· ≫ _) (Functor.prod'_ε_fst _ _)).trans (Category.id_comp _))
      ((congrArg (· ≫ _) (Functor.prod'_ε_snd _ _)).trans (Category.id_comp _))
  refine (Functor.LaxMonoidal.comp_ε F (inclRight X Y ⋙ Φ)).trans ?_
  refine (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_ε (inclRight X Y) Φ)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map e)))

/-- The tensor comparison of a functor followed by a monoidal functor on pairs through the left
factor. -/
theorem comp_inclLeft_μ (F : Z ⥤ X) [F.Monoidal] (a b : Z) :
    μ (F ⋙ inclLeft X Y ⋙ Φ) a b =
      μ Φ (F.obj a, 𝟙_ Y) (F.obj b, 𝟙_ Y) ≫ Φ.map (μ F a b ×ₘ (λ_ (𝟙_ Y)).hom) := by
  have e : μ (inclLeft X Y) (F.obj a) (F.obj b) ≫ (inclLeft X Y).map (μ F a b) =
      (μ F a b ×ₘ (λ_ (𝟙_ Y)).hom) :=
    Prod.ext ((congrArg (· ≫ _) (Functor.prod'_μ_fst _ _ _ _)).trans (Category.id_comp _))
      ((congrArg (· ≫ _) (Functor.prod'_μ_snd _ _ _ _)).trans (Category.comp_id _))
  refine (Functor.LaxMonoidal.comp_μ F (inclLeft X Y ⋙ Φ) a b).trans ?_
  refine (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_μ (inclLeft X Y) Φ _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map e)))

/-- The tensor comparison of a functor followed by a monoidal functor on pairs through the right
factor. -/
theorem comp_inclRight_μ (F : Z ⥤ Y) [F.Monoidal] (a b : Z) :
    μ (F ⋙ inclRight X Y ⋙ Φ) a b =
      μ Φ (𝟙_ X, F.obj a) (𝟙_ X, F.obj b) ≫ Φ.map ((λ_ (𝟙_ X)).hom ×ₘ μ F a b) := by
  have e : μ (inclRight X Y) (F.obj a) (F.obj b) ≫ (inclRight X Y).map (μ F a b) =
      ((λ_ (𝟙_ X)).hom ×ₘ μ F a b) :=
    Prod.ext ((congrArg (· ≫ _) (Functor.prod'_μ_fst _ _ _ _)).trans (Category.comp_id _))
      ((congrArg (· ≫ _) (Functor.prod'_μ_snd _ _ _ _)).trans (Category.id_comp _))
  refine (Functor.LaxMonoidal.comp_μ F (inclRight X Y ⋙ Φ) a b).trans ?_
  refine (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_μ (inclRight X Y) Φ _ _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map e)))

end

section

variable {X : Type u₁} [Category.{v₁} X] {T : Type u₂} [Category.{v₂} T] (Φ : X ⥤ T)

/-- A square between images extends by commuting squares on either side. -/
theorem conj_naturality {a a' b b' c c' d d' : X} {f : a ⟶ a'} {g : b ⟶ b'}
    {p : a ⟶ c} {p' : a' ⟶ c'} {q : d ⟶ b} {q' : d' ⟶ b'} {h : c ⟶ c'} {j : d ⟶ d'}
    {m : Φ.obj c ⟶ Φ.obj d} {m' : Φ.obj c' ⟶ Φ.obj d'}
    (hm : Φ.map h ≫ m' = m ≫ Φ.map j) (hp : f ≫ p' = p ≫ h) (hq : j ≫ q' = q ≫ g) :
    Φ.map f ≫ Φ.map p' ≫ m' ≫ Φ.map q' = (Φ.map p ≫ m ≫ Φ.map q) ≫ Φ.map g := by
  rw [← Φ.map_comp_assoc, hp, Φ.map_comp_assoc, reassoc_of% hm, ← Φ.map_comp, hq]
  simp

/-- A chain of images around a morphism, reduced to a shorter one. -/
theorem chain_eq {o : T} {a a₁ a₂ b b₁ d : X} {u : o ⟶ Φ.obj a} {p₁ : a ⟶ a₁} {p₂ : a₁ ⟶ a₂}
    {p₃ : a₂ ⟶ b} {m : Φ.obj b ⟶ Φ.obj b₁} {g : b₁ ⟶ d} {h : a ⟶ b} {h' : a ⟶ b₁}
    {c : X} {c₁ : a ⟶ c} {c₂ : c ⟶ d} (hp : p₁ ≫ p₂ ≫ p₃ = h)
    (hm : (u ≫ Φ.map h) ≫ m = u ≫ Φ.map h')
    (hq : h' ≫ g = c₁ ≫ c₂) :
    ((u ≫ Φ.map p₁) ≫ Φ.map p₂) ≫ Φ.map p₃ ≫ m ≫ Φ.map g =
      (u ≫ Φ.map c₁) ≫ Φ.map c₂ := by
  subst hp
  simp only [Functor.map_comp, Category.assoc] at hm ⊢
  rw [reassoc_of% hm, ← Φ.map_comp, ← Φ.map_comp, hq]

/-- Two nested conjugates by images with equal composites agree. -/
theorem map_conj_pair {x a b y x₁ y₁ x₂ y₂ : X} {m : Φ.obj a ⟶ Φ.obj b}
    {f₁ : x ⟶ x₁} {f₂ : x₁ ⟶ a} {g₂ : b ⟶ y₁} {g₁ : y₁ ⟶ y}
    {f₁' : x ⟶ x₂} {f₂' : x₂ ⟶ a} {g₂' : b ⟶ y₂} {g₁' : y₂ ⟶ y}
    (hf : f₁ ≫ f₂ = f₁' ≫ f₂') (hg : g₂ ≫ g₁ = g₂' ≫ g₁') :
    Φ.map f₁ ≫ (Φ.map f₂ ≫ m ≫ Φ.map g₂) ≫ Φ.map g₁ =
      Φ.map f₁' ≫ (Φ.map f₂' ≫ m ≫ Φ.map g₂') ≫ Φ.map g₁' := by
  simp only [Category.assoc]
  rw [← Φ.map_comp_assoc, ← Φ.map_comp, hf, hg]
  simp

end

section

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {T : Type u₂} [Category.{v₂} T] [MonoidalCategory T] (Φ : X ⥤ T) [Φ.Monoidal]

/-- A tensor product of chains of images around morphisms, gathered into one chain. -/
theorem chain_tensor {a a' b b' c c' d d' y₀ y₁ y₂ z₀ z₁ z w t : X}
    {p : a ⟶ b} {p' : a' ⟶ b'} {q : c ⟶ d} {q' : c' ⟶ d'}
    {m : Φ.obj b ⟶ Φ.obj c} {m' : Φ.obj b' ⟶ Φ.obj c'}
    {a₁ : a ⊗ a' ⟶ y₀} {a₂ : y₀ ⟶ y₁} {a₃ : y₁ ⟶ y₂} {r : y₂ ⟶ z}
    {h : b ⊗ b' ⟶ z} {n : Φ.obj z ⟶ Φ.obj w} {h' : c ⊗ c' ⟶ w} {g : w ⟶ t}
    {b₁ : d ⊗ d' ⟶ z₀} {b₂ : z₀ ⟶ z₁} {b₃ : z₁ ⟶ t}
    (hp : a₁ ≫ a₂ ≫ a₃ ≫ r = (p ⊗ₘ p') ≫ h)
    (hm : (μ Φ b b' ≫ Φ.map h) ≫ n = (m ⊗ₘ m') ≫ μ Φ c c' ≫ Φ.map h')
    (hq : h' ≫ g = (q ⊗ₘ q') ≫ b₁ ≫ b₂ ≫ b₃) :
    (((μ Φ a a' ≫ Φ.map a₁) ≫ Φ.map a₂) ≫ Φ.map a₃) ≫ Φ.map r ≫ n ≫ Φ.map g =
      ((Φ.map p ≫ m ≫ Φ.map q) ⊗ₘ (Φ.map p' ≫ m' ≫ Φ.map q')) ≫
        (((μ Φ d d' ≫ Φ.map b₁) ≫ Φ.map b₂) ≫ Φ.map b₃) := by
  simp only [Category.assoc] at hm ⊢
  rw [← Φ.map_comp_assoc a₃, ← Φ.map_comp_assoc a₂, ← Φ.map_comp_assoc a₁, hp, Φ.map_comp_assoc,
    ← μ_natural_assoc, reassoc_of% hm, ← Φ.map_comp, hq]
  rw [Φ.map_comp, Φ.map_comp, Φ.map_comp, ← μ_natural_assoc, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc]

end

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}
  (γP : CentralAlgebraComposition C D P) (γT : CentralAlgebraComposition P G T)

/-- The middle isomorphism over `E` between values of the projection of triples. -/
noncomputable def tripleMiddleEIso (e : E.carrier) :
    (tripleProj γP γT).obj (leftE e) ≅ (tripleProj γP γT).obj (rightE e) :=
  γT.proj.mapIso ((γP.rightIso.app e).symm.prod (Iso.refl (𝟙_ G.carrier))) ≪≫
    γT.middle.app e ≪≫
      γT.proj.mapIso ((Functor.Monoidal.εIso γP.proj).prod (Iso.refl (G.leftFunctor.obj e)))

/-- The projection of the last two factors. -/
abbrev pairPart : D.carrier × G.carrier ⥤ T.carrier :=
  inclRight C.carrier (D.carrier × G.carrier) ⋙ tripleProj γP γT

/-- The middle isomorphisms over `E` are natural. -/
theorem tripleMiddleE_naturality {e e' : E.carrier} (f : e ⟶ e') :
    (tripleProj γP γT).map (𝟙 (𝟙_ C.carrier) ×ₘ (D.rightFunctor.map f ×ₘ 𝟙 (𝟙_ G.carrier))) ≫
        tripleMiddleE γP γT e' =
      tripleMiddleE γP γT e ≫
        (tripleProj γP γT).map (𝟙 (𝟙_ C.carrier) ×ₘ (𝟙 (𝟙_ D.carrier) ×ₘ G.leftFunctor.map f)) := by
  have h₁ : γT.proj.map (P.rightFunctor.map f ×ₘ 𝟙 (𝟙_ G.carrier)) ≫ γT.middle.hom.app e' =
      γT.middle.hom.app e ≫ γT.proj.map (𝟙 (𝟙_ P.carrier) ×ₘ G.leftFunctor.map f) :=
    γT.middle.hom.naturality f
  have h₂ : γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ D.rightFunctor.map f) ≫ γP.rightIso.inv.app e' =
      γP.rightIso.inv.app e ≫ P.rightFunctor.map f :=
    γP.rightIso.inv.naturality f
  refine conj_naturality γT.proj h₁ (Prod.ext h₂ ?_) (Prod.ext ?_ ?_)
  · rfl
  · change 𝟙 _ ≫ ε γP.proj = ε γP.proj ≫ γP.proj.map (𝟙 _)
    simp
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The middle isomorphism over `E` of the projection of the last two factors. -/
noncomputable def pairMiddle :
    D.rightFunctor ⋙ inclLeft D.carrier G.carrier ⋙ pairPart γP γT ≅
      G.leftFunctor ⋙ inclRight D.carrier G.carrier ⋙ pairPart γP γT :=
  NatIso.ofComponents (tripleMiddleEIso γP γT) (fun f ↦ tripleMiddleE_naturality γP γT f)

/-- The middle isomorphisms over `E` respect tensor products. -/
theorem pairMiddle_isMonoidal : NatTrans.IsMonoidal (pairMiddle γP γT).hom := by
  have hri : NatTrans.IsMonoidal γP.rightIso.hom := γP.rightIso_isMonoidal
  have hmid : NatTrans.IsMonoidal γT.middle.hom := γT.middle_isMonoidal
  refine { unit := ?_, tensor := fun e e' ↦ ?_ }
  · have hr : (ε γP.proj ≫ γP.proj.map (𝟙 (𝟙_ C.carrier) ×ₘ ε D.rightFunctor)) ≫
        γP.rightIso.inv.app (𝟙_ E.carrier) = ε P.rightFunctor :=
      (congrArg (· ≫ _) (comp_inclRight_ε γP.proj D.rightFunctor).symm).trans
        (NatTrans.IsMonoidal.unit (τ := γP.rightIso.inv))
    have hm : (ε γT.proj ≫ γT.proj.map (ε P.rightFunctor ×ₘ 𝟙 (𝟙_ G.carrier))) ≫
        γT.middle.hom.app (𝟙_ E.carrier) =
        ε γT.proj ≫ γT.proj.map (𝟙 (𝟙_ P.carrier) ×ₘ ε G.leftFunctor) :=
      (congrArg (· ≫ _) (comp_inclLeft_ε γT.proj P.rightFunctor).symm).trans
        ((NatTrans.IsMonoidal.unit (τ := γT.middle.hom)).trans
          (comp_inclRight_ε γT.proj G.leftFunctor))
    have hε : ε (pairPart γP γT) = ε γT.proj ≫ γT.proj.map (ε γP.proj ×ₘ 𝟙 (𝟙_ G.carrier)) :=
      (inclRight_comp_ε (tripleProj γP γT)).trans (tripleProj_ε γP γT)
    rw [comp_inclLeft_ε, comp_inclRight_ε, hε]
    refine chain_eq γT.proj (Prod.ext ?_ ?_) hm (Prod.ext ?_ ?_)
    · exact (Category.assoc _ _ _).symm.trans hr
    · exact (Category.id_comp _).trans (Category.id_comp _)
    · change 𝟙 _ ≫ ε γP.proj = ε γP.proj ≫ γP.proj.map (𝟙 _)
      simp
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have hr : (μ γP.proj (𝟙_ C.carrier, D.rightFunctor.obj e)
          (𝟙_ C.carrier, D.rightFunctor.obj e') ≫
          γP.proj.map ((λ_ (𝟙_ C.carrier)).hom ×ₘ μ D.rightFunctor e e')) ≫
        γP.rightIso.inv.app (e ⊗ e') =
        (γP.rightIso.inv.app e ⊗ₘ γP.rightIso.inv.app e') ≫ μ P.rightFunctor e e' :=
      (congrArg (· ≫ _) (comp_inclRight_μ γP.proj D.rightFunctor e e').symm).trans
        (NatTrans.IsMonoidal.tensor (τ := γP.rightIso.inv) e e')
    have hm : (μ γT.proj (P.rightFunctor.obj e, 𝟙_ G.carrier)
          (P.rightFunctor.obj e', 𝟙_ G.carrier) ≫
          γT.proj.map (μ P.rightFunctor e e' ×ₘ (λ_ (𝟙_ G.carrier)).hom)) ≫
        γT.middle.hom.app (e ⊗ e') =
        (γT.middle.hom.app e ⊗ₘ γT.middle.hom.app e') ≫
          μ γT.proj (𝟙_ P.carrier, G.leftFunctor.obj e) (𝟙_ P.carrier, G.leftFunctor.obj e') ≫
            γT.proj.map ((λ_ (𝟙_ P.carrier)).hom ×ₘ μ G.leftFunctor e e') :=
      (congrArg (· ≫ _) (comp_inclLeft_μ γT.proj P.rightFunctor e e').symm).trans
        ((NatTrans.IsMonoidal.tensor (τ := γT.middle.hom) e e').trans
          (congrArg (_ ≫ ·) (comp_inclRight_μ γT.proj G.leftFunctor e e')))
    have hμ : ∀ a b, μ (pairPart γP γT) a b = (μ γT.proj _ _ ≫
        γT.proj.map (μ γP.proj (𝟙_ C.carrier, a.1) (𝟙_ C.carrier, b.1) ×ₘ 𝟙 (a.2 ⊗ b.2))) ≫
          (tripleProj γP γT).map ((λ_ (𝟙_ C.carrier)).hom ×ₘ 𝟙 (a ⊗ b)) := fun a b ↦
      (inclRight_comp_μ (tripleProj γP γT) a b).trans
        (congrArg (· ≫ _) (tripleProj_μ γP γT _ _))
    rw [comp_inclLeft_μ, comp_inclRight_μ, hμ, hμ]
    refine chain_tensor γT.proj (Prod.ext ?_ ?_) hm (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ hr
      change μ γP.proj _ _ ≫ γP.proj.map _ ≫ γP.proj.map _ ≫ γP.rightIso.inv.app (e ⊗ e') =
        (μ γP.proj _ _ ≫ γP.proj.map _) ≫ γP.rightIso.inv.app (e ⊗ e')
      refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans ?_
      refine congrArg (fun t ↦ (μ γP.proj _ _ ≫ t) ≫ _) ?_
      refine (γP.proj.map_comp _ _).symm.trans (congrArg γP.proj.map (Prod.ext ?_ ?_))
      · exact Category.comp_id _
      · exact Category.id_comp _
    · change 𝟙 _ ≫ 𝟙 _ ≫ (λ_ _).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (λ_ _).hom
      simp
    · change (λ_ (𝟙_ P.carrier)).hom ≫ ε γP.proj =
        (ε γP.proj ⊗ₘ ε γP.proj) ≫ μ γP.proj (𝟙_ _) (𝟙_ _) ≫
          γP.proj.map ((λ_ (𝟙_ C.carrier)).hom ×ₘ 𝟙 _) ≫
            γP.proj.map (𝟙 _ ×ₘ (λ_ (𝟙_ D.carrier)).hom)
      rw [← γP.proj.map_comp, tensorHom_def']
      have e₁ : ((λ_ (𝟙_ C.carrier)).hom ×ₘ 𝟙 (𝟙_ D.carrier ⊗ 𝟙_ D.carrier)) ≫
          (𝟙 (𝟙_ C.carrier) ×ₘ (λ_ (𝟙_ D.carrier)).hom) = (λ_ (𝟙_ (C.carrier × D.carrier))).hom :=
        Prod.ext (Category.comp_id _) (Category.id_comp _)
      erw [e₁]
      rw [Category.assoc, ← Functor.LaxMonoidal.left_unitality]
      exact (leftUnitor_naturality _).symm
    · change μ G.leftFunctor e e' ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ ≫ μ G.leftFunctor e e'
      simp

/-- The middle isomorphisms over `E` of the last two factors cross pairs by half-braidings. -/
theorem pairMiddle_crosses : MiddleCrosses (F := D.central.right) (G := G.central.left)
    (pairMiddle γP γT) := by
  intro e y
  let K := inclRight C.carrier (D.carrier × G.carrier)
  let θ : ∀ e, (tripleProj γP γT).obj (K.obj (D.rightFunctor.obj e, 𝟙_ G.carrier)) ⟶
      (tripleProj γP γT).obj (K.obj (𝟙_ D.carrier, G.leftFunctor.obj e)) :=
    tripleMiddleE γP γT
  have h₁ := whiskerRight_middle_comp K (tripleProj γP γT)
    (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
    (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) θ y e
  have h₂ := whiskeredMiddle_comp K (tripleProj γP γT)
    (l := fun e ↦ (D.rightFunctor.obj e, 𝟙_ G.carrier))
    (r := fun e ↦ (𝟙_ D.carrier, G.leftFunctor.obj e)) θ y e
  refine h₁.trans ((congrArg (fun t ↦ (tripleProj γP γT).map _ ≫ t ≫ (tripleProj γP γT).map _)
    (tripleMiddleE_crosses γP γT e (𝟙_ C.carrier, y))).trans ?_)
  refine Eq.trans ?_ (congrArg (fun t ↦ (pairPart γP γT).map _ ≫ t ≫ (pairPart γP γT).map _)
    h₂).symm
  have hδ₁ : ∀ a b, (δ K a b).1 = (λ_ (𝟙_ C.carrier)).inv := fun a b ↦ Functor.prod'_δ_fst _ _ a b
  have hδ₂ : ∀ a b, (δ K a b).2 = 𝟙 (a ⊗ b) := fun a b ↦ Functor.prod'_δ_snd _ _ a b
  have hμ₁ : ∀ a b, (μ K a b).1 = (λ_ (𝟙_ C.carrier)).hom := fun a b ↦ Functor.prod'_μ_fst _ _ a b
  have hμ₂ : ∀ a b, (μ K a b).2 = 𝟙 (a ⊗ b) := fun a b ↦ Functor.prod'_μ_snd _ _ a b
  refine map_conj_pair (tripleProj γP γT) (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change (δ K _ y).1 ≫ _ = _ ≫ (δ K y _).1
    rw [hδ₁, hδ₁]
    change (λ_ (𝟙_ C.carrier)).inv ≫ ((λ_ _).hom ≫ (ρ_ _).inv) = 𝟙 _ ≫ (λ_ (𝟙_ C.carrier)).inv
    monoidal
  · change (δ K (D.rightFunctor.obj e, 𝟙_ G.carrier) y).2 ≫ _ =
      _ ≫ (δ K y (D.rightFunctor.obj e, 𝟙_ G.carrier)).2
    rw [hδ₂, hδ₂]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · change _ ≫ (μ K _ y).1 = (μ K y _).1 ≫ _
    rw [hμ₁, hμ₁]
    change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ (𝟙_ C.carrier)).hom =
      (λ_ (𝟙_ C.carrier)).hom ≫ 𝟙 _
    monoidal
  · change _ ≫ (μ K (𝟙_ D.carrier, G.leftFunctor.obj e) y).2 =
      (μ K y (𝟙_ D.carrier, G.leftFunctor.obj e)).2 ≫ _
    rw [hμ₂, hμ₂]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Cocontinuity of the projection of the last two factors in each variable. -/
theorem isCocontinuousBilinear_pairPart :
    IsCocontinuousBilinear k (Functor.curry.obj (pairPart γP γT)) where
  cocontinuousLinear_left d := by
    refine (γT.cocontinuousBilinear.cocontinuousLinear_left
      (γP.proj.obj (𝟙_ C.carrier, d))).of_iso (NatIso.ofComponents (fun g ↦ Iso.refl _) ?_)
    intro g g' f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg γT.proj.map (Prod.ext (γP.proj.map_id _).symm rfl)
  cocontinuousLinear_right g := by
    refine ((γP.cocontinuousBilinear.cocontinuousLinear_left (𝟙_ C.carrier)).comp
      (γT.cocontinuousBilinear.cocontinuousLinear_right g)).of_iso
        (NatIso.ofComponents (fun d ↦ Iso.refl _) ?_)
    intro d d' f
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end CentralAlgebraComposition

end Canon
