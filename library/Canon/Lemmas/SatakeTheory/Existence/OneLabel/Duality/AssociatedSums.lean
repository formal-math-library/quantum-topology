import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.DualAssociativity

/-!
# Sums of associated classes

If classes `μ^*S ⟶ A ⊠ B` for composites of three factors are associated, then so are the sums of
their restrictions along maps into `S`.

## Main results

* `CategoryTheory.Abelian.Ext.mapExactFunctor_comp_naturality`: naturality of a composite with a
  comparison of functors in the middle.
* `LanglandsSatake.AssociatorSystem.areAssociated_sum`
-/

noncomputable section

universe w v v' u u' w₁ w₂ w₃

open CategoryTheory Limits Abelian LanglandsSatake

namespace CategoryTheory.Abelian.Ext

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [Abelian B]
  [Abelian C] [Abelian D] [HasExt.{w₁} B] [HasExt.{w₂} C] [HasExt.{w₃} D] {H : A ⥤ B} {F : B ⥤ D}
  {K : A ⥤ C} {G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (θ : H ⋙ F ⟶ K ⋙ G)

/-- Composites with a comparison of functors in the middle are natural. -/
theorem mapExactFunctor_comp_naturality {S S' : A} (g : S ⟶ S') {X : C} {Y Y' : B} {m n l : ℕ}
    (h : n + m = l) (x : Ext.{w₂} (K.obj S') X m) (y : Ext.{w₁} Y' (H.obj S') n)
    (z : Ext.{w₁} Y (H.obj S) n) (a : Y ⟶ Y')
    (hz : (Ext.mk₀ a).comp y (zero_add n) = z.comp (Ext.mk₀ (H.map g)) (add_zero n)) :
    (z.mapExactFunctor F).comp ((Ext.mk₀ (θ.app S)).comp
        (((Ext.mk₀ (K.map g)).comp x (zero_add m)).mapExactFunctor G) (zero_add m)) h =
      (Ext.mk₀ (F.map a)).comp ((y.mapExactFunctor F).comp ((Ext.mk₀ (θ.app S')).comp
        (x.mapExactFunctor G) (zero_add m)) h) (zero_add l) := by
  have e := congrArg (fun t => (t.mapExactFunctor F).comp ((Ext.mk₀ (θ.app S')).comp
    (x.mapExactFunctor G) (zero_add m)) h) hz
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc _ _ _ (zero_add n) h (by omega),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀_assoc] at e
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀_assoc, e]
  exact congrArg (fun t => (z.mapExactFunctor F).comp ((Ext.mk₀ t).comp _ (zero_add m)) h)
    (θ.naturality g).symm

end CategoryTheory.Abelian.Ext

namespace LanglandsSatake.AssociatorSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {P Q R U V' W : V}

/-- Restriction of both classes of a composite over `μ × 1`. -/
theorem firstComp_restrict {μ : (E.tensor.obj P).obj Q ⟶ U} {ν : (E.tensor.obj U).obj R ⟶ W}
    {A : M P} {B : M Q} {C : M R} {S N : M U} {D T D' : M W} {m n l : ℕ} (h : n + m = l)
    (x : Ext ((Φ.pull μ).obj N) (((E.ext P Q).obj A).obj B) m)
    (y : Ext ((Φ.pull ν).obj D') (((E.ext U R).obj N).obj C) n) (g : S ⟶ N) (e : T ⟶ D')
    (f : D ⟶ T) (z : Ext ((Φ.pull ν).obj T) (((E.ext U R).obj S).obj C) n)
    (hz : (Ext.mk₀ ((Φ.pull ν).map e)).comp y (zero_add n) =
      z.comp (Ext.mk₀ (((E.ext U R).map g).app C)) (add_zero n)) :
    firstComp h ((Ext.mk₀ ((Φ.pull μ).map g)).comp x (zero_add m))
        ((Ext.mk₀ ((Φ.pull ν).map f)).comp z (zero_add n)) =
      (Ext.mk₀ ((Φ.pull (E.tmap μ (𝟙 R))).map ((Φ.pull ν).map (f ≫ e)))).comp
        (firstComp h x y) (zero_add l) :=
  Ext.mapExactFunctor_comp_naturality (E.thetaLeft μ C) g h x y _ ((Φ.pull ν).map (f ≫ e)) (by
    rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc, hz, Ext.comp_assoc_of_third_deg_zero]; rfl)

/-- Restriction of both classes of a composite over `1 × μ`. -/
theorem lastComp_restrict {μ : (E.tensor.obj Q).obj R ⟶ V'} {ν : (E.tensor.obj P).obj V' ⟶ W}
    {A : M P} {B : M Q} {C : M R} {S N : M V'} {D T D' : M W} {m n l : ℕ} (h : n + m = l)
    (x : Ext ((Φ.pull μ).obj N) (((E.ext Q R).obj B).obj C) m)
    (y : Ext ((Φ.pull ν).obj D') (((E.ext P V').obj A).obj N) n) (g : S ⟶ N) (e : T ⟶ D')
    (f : D ⟶ T) (z : Ext ((Φ.pull ν).obj T) (((E.ext P V').obj A).obj S) n)
    (hz : (Ext.mk₀ ((Φ.pull ν).map e)).comp y (zero_add n) =
      z.comp (Ext.mk₀ (((E.ext P V').obj A).map g)) (add_zero n)) :
    lastComp h ((Ext.mk₀ ((Φ.pull μ).map g)).comp x (zero_add m))
        ((Ext.mk₀ ((Φ.pull ν).map f)).comp z (zero_add n)) =
      (Ext.mk₀ ((Φ.pull (E.tmap (𝟙 P) μ)).map ((Φ.pull ν).map (f ≫ e)))).comp
        (lastComp h x y) (zero_add l) :=
  Ext.mapExactFunctor_comp_naturality (E.thetaRight μ A) g h x y _ ((Φ.pull ν).map (f ≫ e)) (by
    rw [Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc, hz, Ext.comp_assoc_of_third_deg_zero])

variable {N : AssociatorSystem E} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ V'}
  {μPV : (E.tensor.obj P).obj V' ⟶ W}
  {hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPV = E.tmap μPQ (𝟙 R) ≫ μUR}

/-- Associated classes stay associated when restricted. -/
theorem AreAssociated.restrict {A : M P} {B : M Q} {C : M R} {D D' : M W} {l : ℕ}
    {z : Ext ((Φ.pull (E.tmap μPQ (𝟙 R))).obj ((Φ.pull μUR).obj D'))
      (((E.ext _ R).obj (((E.ext P Q).obj A).obj B)).obj C) l}
    {z' : Ext ((Φ.pull (E.tmap (𝟙 P) μQR)).obj ((Φ.pull μPV).obj D'))
      (((E.ext P _).obj A).obj (((E.ext Q R).obj B).obj C)) l} (h : N.AreAssociated hμ z z')
    (d : D ⟶ D') :
    N.AreAssociated hμ
      ((Ext.mk₀ ((Φ.pull (E.tmap μPQ (𝟙 R))).map ((Φ.pull μUR).map d))).comp z (zero_add l))
      ((Ext.mk₀ ((Φ.pull (E.tmap (𝟙 P) μQR)).map ((Φ.pull μPV).map d))).comp z' (zero_add l)) := by
  unfold AreAssociated at h ⊢
  have e₁ := (Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).naturality d
  have e₂ := (Φ.compMap (N.assocV P Q R) _ _ hμ).naturality d
  have e₃ := (Φ.compMap (E.tmap (𝟙 P) μQR) μPV _ rfl).naturality d
  dsimp only [Functor.comp_map] at e₁ e₂ e₃
  rw [Ext.mk₀_comp_mk₀_assoc, ← e₁, ← Ext.mk₀_comp_mk₀_assoc, h, Ext.mk₀_comp_mk₀_assoc,
    reassoc_of% e₂, ← Functor.map_comp, e₃, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Functor.map_comp]
  exact congrArg (fun t => (Ext.mk₀ t).comp _ (zero_add l)) (Category.assoc _ _ _).symm

variable (N hμ)

/-- **Sums of associated classes.**  If classes for composites of three factors are associated, then
so are the sums of their restrictions. -/
theorem areAssociated_sum {A : M P} {B : M Q} {C : M R} {AB : M U} {BC : M V'} {ABC D : M W}
    {m n m' n' l : ℕ} (h : n + m = l) (h' : n' + m' = l)
    (ψ : Ext ((Φ.pull μPQ).obj AB) (((E.ext P Q).obj A).obj B) m)
    (χ : Ext ((Φ.pull μUR).obj ABC) (((E.ext U R).obj AB).obj C) n)
    (ψ' : Ext ((Φ.pull μQR).obj BC) (((E.ext Q R).obj B).obj C) m')
    (χ' : Ext ((Φ.pull μPV).obj ABC) (((E.ext P V').obj A).obj BC) n')
    (hψ : N.AreAssociated hμ (firstComp h ψ χ) (lastComp h' ψ' χ'))
    {κ κ' : Type} [Fintype κ] [Fintype κ'] {S : κ → M U} {T : κ → M W} (g : ∀ i, S i ⟶ AB)
    (e : ∀ i, T i ⟶ ABC) (f : ∀ i, D ⟶ T i)
    (ω : ∀ i, Ext ((Φ.pull μUR).obj (T i)) (((E.ext U R).obj (S i)).obj C) n)
    (hω : ∀ i, (Ext.mk₀ ((Φ.pull μUR).map (e i))).comp χ (zero_add n) =
      (ω i).comp (Ext.mk₀ (((E.ext U R).map (g i)).app C)) (add_zero n))
    {S' : κ' → M V'} {T' : κ' → M W} (g' : ∀ i, S' i ⟶ BC) (e' : ∀ i, T' i ⟶ ABC)
    (f' : ∀ i, D ⟶ T' i)
    (ω' : ∀ i, Ext ((Φ.pull μPV).obj (T' i)) (((E.ext P V').obj A).obj (S' i)) n')
    (hω' : ∀ i, (Ext.mk₀ ((Φ.pull μPV).map (e' i))).comp χ' (zero_add n') =
      (ω' i).comp (Ext.mk₀ (((E.ext P V').obj A).map (g' i))) (add_zero n'))
    (hf : ∑ i, f i ≫ e i = ∑ i, f' i ≫ e' i) :
    N.AreAssociated hμ
      (∑ i, firstComp h ((Ext.mk₀ ((Φ.pull μPQ).map (g i))).comp ψ (zero_add m))
        ((Ext.mk₀ ((Φ.pull μUR).map (f i))).comp (ω i) (zero_add n)))
      (∑ i, lastComp h' ((Ext.mk₀ ((Φ.pull μQR).map (g' i))).comp ψ' (zero_add m'))
        ((Ext.mk₀ ((Φ.pull μPV).map (f' i))).comp (ω' i) (zero_add n'))) := by
  have h₁ := Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : κ) _ =>
    firstComp_restrict h ψ χ (g i) (e i) (f i) (ω i) (hω i)
  have h₂ := Finset.sum_congr (s₁ := Finset.univ) rfl fun (i : κ') _ =>
    lastComp_restrict h' ψ' χ' (g' i) (e' i) (f' i) (ω' i) (hω' i)
  rw [← Ext.sum_comp, ← Ext.mk₀_sum, ← Functor.map_sum, ← Functor.map_sum] at h₁ h₂
  rw [h₁, h₂, ← hf]
  exact hψ.restrict _

end LanglandsSatake.AssociatorSystem
