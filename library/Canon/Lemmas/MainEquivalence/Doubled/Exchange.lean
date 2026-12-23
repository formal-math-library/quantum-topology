import Canon.Lemmas.MainEquivalence.Doubled.Cylinders

/-!
# The exchange of two retractions

Let `Φ` be a contravariant functor from spaces to categories with direct images along the maps
`d : A' ⟶ A` and `i : A ⟶ K`, and let `s : A ⟶ A` be a map with `d ≫ s = d`.  Suppose that `s ≫ i`
and `i` are homotopic, by a homotopy that is on `A'` a conjugate of an automorphism `α` of the
identity.  Then `s` exchanges the inverse images along retractions of `d`, after the direct image
along `i` and up to a conjugate of `α`.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_of_swap`: the exchange for functors with adjoints.
* `SatakeTheory.MainEquivalence.exists_swapTransformations`: the transformations of the homotopies.
* `SatakeTheory.MainEquivalence.exists_exchange`: the exchange of retractions.
-/

universe v u

open CategoryTheory Opposite

namespace SatakeTheory.MainEquivalence

/-- **The swap of maps to an image of `T`.** -/
theorem exists_iso_of_swap {A M G : Type*} [Category* A] [Category* M] [Category* G]
    {I : A ⥤ M} {S : M ⥤ M} {D : M ⥤ G} {R : M ⥤ A} {T : G ⥤ M} (a : I ⊣ R) (b : D ⊣ T)
    (θ : I ⟶ I ⋙ S) (c : S ⋙ D ⟶ D) (κ : I ⋙ D ≅ I ⋙ D) (α : 𝟭 M ⟶ 𝟭 M)
    (h : ∀ N, D.map (θ.app N) ≫ c.app (I.obj N) =
      κ.hom.app N ≫ D.map (α.app (I.obj N)) ≫ κ.inv.app N) (P : G) :
    ∃ g : R.obj (T.obj P) ≅ R.obj (T.obj P), ∀ {V : M} (u : D.obj V ⟶ P),
      ∃ Θ : R.obj V ⟶ R.obj (S.obj V), Θ ≫ R.map (b.homEquiv _ _ (c.app V ≫ u)) =
        R.map (b.homEquiv _ _ u) ≫ g.hom ≫ R.map (α.app (T.obj P)) ≫ g.inv := by
  let Θ (V : M) : R.obj V ⟶ R.obj (S.obj V) :=
    a.homEquiv _ _ (θ.app (R.obj V) ≫ S.map (a.counit.app V))
  have hΘ (V : M) : I.map (Θ V) ≫ a.counit.app (S.obj V) =
      θ.app (R.obj V) ≫ S.map (a.counit.app V) :=
    (a.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  let c' : S.obj (T.obj P) ⟶ T.obj P := b.homEquiv _ _ (c.app (T.obj P) ≫ b.counit.app P)
  have hc : D.map c' ≫ b.counit.app P = c.app (T.obj P) ≫ b.counit.app P :=
    (b.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  let Q := R.obj (T.obj P)
  let e : D.obj (I.obj Q) ⟶ P := D.map (a.counit.app (T.obj P)) ≫ b.counit.app P
  have he (g : Q ⟶ Q) : D.map (I.map g) ≫ e = (b.homEquiv _ _).symm ((a.homEquiv _ _).symm g) := by
    simp [e, Q, Adjunction.homEquiv_counit]
  have key (f : D.obj (I.obj Q) ⟶ P) : ∃ g, D.map (I.map g) ≫ e = f :=
    ⟨a.homEquiv _ _ (b.homEquiv _ _ f), by rw [he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩
  have inj {g g' : Q ⟶ Q} (h : D.map (I.map g) ≫ e = D.map (I.map g') ≫ e) : g = g' := by
    rwa [he, he, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨g, hg⟩ := key (κ.inv.app _ ≫ e)
  obtain ⟨g', hg'⟩ := key (κ.hom.app _ ≫ e)
  have hκ (f : Q ⟶ Q) (z : D.obj (I.obj Q) ⟶ P) :
      D.map (I.map f) ≫ κ.hom.app _ ≫ z = κ.hom.app _ ≫ D.map (I.map f) ≫ z :=
    κ.hom.naturality_assoc f z
  have hκ' (f : Q ⟶ Q) (z : D.obj (I.obj Q) ⟶ P) :
      D.map (I.map f) ≫ κ.inv.app _ ≫ z = κ.inv.app _ ≫ D.map (I.map f) ≫ z :=
    κ.inv.naturality_assoc f z
  have hg₁ : g ≫ g' = 𝟙 _ := inj (by simp [hg', hκ, hg])
  have hg₂ : g' ≫ g = 𝟙 _ := inj (by simp [hg', hκ', hg])
  have hα {U V : M} (f : U ⟶ V) (z : D.obj V ⟶ P) :
      D.map f ≫ D.map (α.app V) ≫ z = D.map (α.app U) ≫ D.map f ≫ z := by
    simpa using congrArg (D.map · ≫ z) (α.naturality f)
  have ha {U V : M} (f : U ⟶ V) (z : D.obj V ⟶ P) : D.map (I.map (R.map f)) ≫
      D.map (a.counit.app V) ≫ z = D.map (a.counit.app U) ≫ D.map f ≫ z := by
    rw [← D.map_comp_assoc, ← D.map_comp_assoc]
    exact congrArg (D.map · ≫ z) (a.counit_naturality f)
  have h₂ : Θ (T.obj P) ≫ R.map c' = g ≫ R.map (α.app (T.obj P)) ≫ g' := by
    have h₂ : D.map (I.map (R.map (α.app (T.obj P)))) ≫ e = D.map (α.app _) ≫ e :=
      (ha _ _).trans (hα _ _)
    have h₄ : D.map (I.map (Θ (T.obj P))) ≫ D.map (I.map (R.map c')) ≫ e =
        D.map (θ.app (R.obj (T.obj P))) ≫ c.app (I.obj (R.obj (T.obj P))) ≫ e := by
      have h₅ := c.naturality_assoc (a.counit.app (T.obj P)) (b.counit.app P)
      have h₆ := congrArg (D.map · ≫ c.app _ ≫ b.counit.app P) (hΘ (T.obj P))
      simp only [D.map_comp, Category.assoc] at h₆
      exact (congrArg (_ ≫ ·) ((ha _ _).trans (congrArg (_ ≫ ·) hc))).trans (h₆.trans
        (congrArg (_ ≫ ·) h₅))
    refine inj ?_
    simp only [I.map_comp, D.map_comp, Category.assoc, hg', hκ, h₂, hα, hg, h₄]
    rw [reassoc_of% h]
  refine ⟨⟨g, g', hg₁, hg₂⟩, fun {V} u => ⟨Θ V, ?_⟩⟩
  let t : V ⟶ T.obj P := b.homEquiv _ _ u
  have ht : b.homEquiv _ _ (c.app V ≫ u) = S.map t ≫ c' := by
    refine (b.homEquiv _ _).symm.injective ?_
    have h₁ := c.naturality_assoc t (b.counit.app P)
    have h₂ : D.map t ≫ b.counit.app P = u :=
      (b.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [Equiv.symm_apply_apply, b.homEquiv_counit, D.map_comp, Category.assoc, hc]
    exact (h₁.trans (congrArg _ h₂)).symm
  have h₃ : Θ V ≫ R.map (S.map t) = R.map t ≫ Θ (T.obj P) := by
    rw [← a.homEquiv_naturality_right, ← a.homEquiv_naturality_left, Category.assoc, ← S.map_comp,
      ← a.counit_naturality, S.map_comp]
    exact congrArg _ (θ.naturality_assoc (R.map t) _).symm
  rw [ht, R.map_comp, reassoc_of% h₃, h₂]

variable {O : Type*} [Category* O]

/-- **The transformations of a swap.** -/
theorem exists_swapTransformations {Φ : Oᵒᵖ ⥤ Cat.{v, u}} {A C A' C' K : O} (Y : Cylinder Φ A C)
    (Y' : Cylinder Φ A' C') {d : A' ⟶ A} {d' : C' ⟶ C} (h₀ : Y'.i₀ ≫ d' = d ≫ Y.i₀)
    (h₁ : Y'.i₁ ≫ d' = d ≫ Y.i₁) (h₂ : d' ≫ Y.p = Y'.p ≫ d) {s : A ⟶ A} {i j : A ⟶ K}
    {h f : C ⟶ K} {m : C ⟶ A}
    (hi₀ : Y.i₀ ≫ h = i) (hi₁ : Y.i₁ ≫ h = s ≫ i) (hf₀ : Y.i₀ ≫ f = i) (hf₁ : Y.i₁ ≫ f = j)
    (hm₀ : Y.i₀ ≫ m = 𝟙 A) (hm₁ : Y.i₁ ≫ m = 𝟙 A) (hs : d ≫ s = d) (hj : d ≫ i = d ≫ j)
    (hd : d' ≫ h = d' ≫ m ≫ j) :
    ∃ (θ : pull Φ i ⟶ pull Φ i ⋙ pull Φ s) (κ : pull Φ i ⋙ pull Φ d ≅ pull Φ i ⋙ pull Φ d)
      (α : 𝟭 (Φ.obj (op A)) ⟶ 𝟭 _),
      (∀ N, (pull Φ d).map (θ.app N) ≫
          (eqToHom (by rw [← pull_comp, hs]) : pull Φ s ⋙ pull Φ d ⟶ pull Φ d).app _ =
        κ.hom.app N ≫ (pull Φ d).map (α.app ((pull Φ i).obj N)) ≫ κ.inv.app N) ∧
      ∀ E, HEq (α.app E) (Y.transport.hom.app ((pull Φ m).obj E)) := by
  let θ : pull Φ i ⟶ pull Φ i ⋙ pull Φ s :=
    eqToHom (by rw [← hi₀]; exact pull_comp Φ _ _) ≫
      Functor.whiskerLeft (pull Φ h) Y.transport.hom ≫
        eqToHom (by rw [← pull_comp, ← pull_comp, hi₁])
  let α : 𝟭 (Φ.obj (op A)) ⟶ 𝟭 _ :=
    eqToHom (by rw [← pull_id, ← hm₀]; exact pull_comp Φ _ _) ≫
      Functor.whiskerLeft (pull Φ m) Y.transport.hom ≫ eqToHom (by rw [← pull_id, ← pull_comp, hm₁])
  let e : pull Φ i ≅ pull Φ j :=
    eqToIso (by rw [← hf₀]; exact pull_comp Φ _ _) ≪≫
      Functor.isoWhiskerLeft (pull Φ f) Y.transport ≪≫ eqToIso (by rw [← pull_comp, hf₁])
  let κ : pull Φ i ⋙ pull Φ d ≅ pull Φ i ⋙ pull Φ d :=
    eqToIso (by rw [← pull_comp, hj, pull_comp]) ≪≫ Functor.isoWhiskerRight e.symm (pull Φ d)
  refine ⟨θ, κ, α, fun N => ?_, fun E => ?_⟩
  · have h₃ : e.inv.app N ≫ α.app ((pull Φ i).obj N) ≫ e.hom.app N = α.app ((pull Φ j).obj N) :=
      (α.naturality_assoc (e.inv.app N) _).trans (by simp)
    have h₄ : (pull Φ d').obj ((pull Φ h).obj N) =
        (pull Φ d').obj ((pull Φ m).obj ((pull Φ j).obj N)) := by
      have := congrArg (pull Φ) hd
      rw [pull_comp, pull_comp, pull_comp] at this
      exact congrArg (·.obj N) this
    trans eqToHom (Cylinder.pull_square hj N) ≫ (pull Φ d).map (α.app ((pull Φ j).obj N)) ≫
      eqToHom (Cylinder.pull_square hj N).symm
    · simp [θ, α, eqToHom_app, eqToHom_map, Y'.map_transport h₀ h₁ h₂, app_eq_of_obj_eq _ h₄]
    · simp [← h₃, κ, eqToHom_app]
  · simp [α, eqToHom_app]

/-- **The swap.** -/
theorem exists_iso_of_cylinders {Φ : Oᵒᵖ ⥤ Cat.{v, u}} {A C A' C' K : O} (Y : Cylinder Φ A C)
    (Y' : Cylinder Φ A' C') {d : A' ⟶ A} {d' : C' ⟶ C} (h₀ : Y'.i₀ ≫ d' = d ≫ Y.i₀)
    (h₁ : Y'.i₁ ≫ d' = d ≫ Y.i₁) (h₂ : d' ≫ Y.p = Y'.p ≫ d) {s : A ⟶ A} {i j : A ⟶ K}
    {h f : C ⟶ K} {m : C ⟶ A}
    (hi₀ : Y.i₀ ≫ h = i) (hi₁ : Y.i₁ ≫ h = s ≫ i) (hf₀ : Y.i₀ ≫ f = i) (hf₁ : Y.i₁ ≫ f = j)
    (hm₀ : Y.i₀ ≫ m = 𝟙 A) (hm₁ : Y.i₁ ≫ m = 𝟙 A) (hs : d ≫ s = d) (hj : d ≫ i = d ≫ j)
    (hd : d' ≫ h = d' ≫ m ≫ j) {R : Φ.obj (op A) ⥤ Φ.obj (op K)}
    {T : Φ.obj (op A') ⥤ Φ.obj (op A)} (a : pull Φ i ⊣ R) (b : pull Φ d ⊣ T) :
    ∃ α : 𝟭 (Φ.obj (op A)) ⟶ 𝟭 _,
      (∀ E, HEq (α.app E) (Y.transport.hom.app ((pull Φ m).obj E))) ∧
      ∀ P, ∃ g : R.obj (T.obj P) ≅ R.obj (T.obj P), ∀ {V : Φ.obj (op A)} (u : (pull Φ d).obj V ⟶ P),
        ∃ Θ : R.obj V ⟶ R.obj ((pull Φ s).obj V), Θ ≫ R.map (b.homEquiv _ _
            ((eqToHom (by rw [← pull_comp, hs]) : pull Φ s ⋙ pull Φ d ⟶ pull Φ d).app V ≫ u)) =
          R.map (b.homEquiv _ _ u) ≫ g.hom ≫ R.map (α.app (T.obj P)) ≫ g.inv := by
  obtain ⟨θ, κ, α, h, hα⟩ := exists_swapTransformations Y Y' h₀ h₁ h₂ hi₀ hi₁ hf₀ hf₁ hm₀ hm₁ hs hj
    hd
  exact ⟨α, hα, exists_iso_of_swap a b θ _ κ α h⟩

/-- The map from the inverse image along `q` to the direct image along a section `d` of `q`. -/
def toDirectImage {Φ : Oᵒᵖ ⥤ Cat.{v, u}} {A A' : O} {d : A' ⟶ A} {T : Φ.obj (op A') ⥤ Φ.obj (op A)}
    (b : pull Φ d ⊣ T) {q : A ⟶ A'} (h : d ≫ q = 𝟙 A') (N : Φ.obj (op A')) :
    (pull Φ q).obj N ⟶ T.obj N :=
  b.homEquiv _ _ ((eqToHom (by rw [← pull_comp, h, pull_id]) : pull Φ q ⋙ pull Φ d ⟶ 𝟭 _).app N)

/-- **The exchange**: if `s` maps a retraction `q` of `d` to `q'`, then so does a conjugate of `α`
on the direct images along `i`. -/
theorem exists_exchange {Φ : Oᵒᵖ ⥤ Cat.{v, u}} {A C A' C' K : O} (Y : Cylinder Φ A C)
    (Y' : Cylinder Φ A' C') {d : A' ⟶ A} {d' : C' ⟶ C} (h₀ : Y'.i₀ ≫ d' = d ≫ Y.i₀)
    (h₁ : Y'.i₁ ≫ d' = d ≫ Y.i₁) (h₂ : d' ≫ Y.p = Y'.p ≫ d) {s : A ⟶ A} {i j : A ⟶ K}
    {h f : C ⟶ K} {m : C ⟶ A}
    (hi₀ : Y.i₀ ≫ h = i) (hi₁ : Y.i₁ ≫ h = s ≫ i) (hf₀ : Y.i₀ ≫ f = i) (hf₁ : Y.i₁ ≫ f = j)
    (hm₀ : Y.i₀ ≫ m = 𝟙 A) (hm₁ : Y.i₁ ≫ m = 𝟙 A) (hs : d ≫ s = d) (hj : d ≫ i = d ≫ j)
    (hd : d' ≫ h = d' ≫ m ≫ j) {R : Φ.obj (op A) ⥤ Φ.obj (op K)}
    {T : Φ.obj (op A') ⥤ Φ.obj (op A)} (a : pull Φ i ⊣ R) (b : pull Φ d ⊣ T) :
    ∃ α : 𝟭 (Φ.obj (op A)) ⟶ 𝟭 _,
      (∀ E, HEq (α.app E) (Y.transport.hom.app ((pull Φ m).obj E))) ∧
      ∀ N, ∃ g : R.obj (T.obj N) ≅ R.obj (T.obj N), ∀ (q q' : A ⟶ A') (hq : d ≫ q = 𝟙 A')
        (hq' : d ≫ q' = 𝟙 A'), s ≫ q = q' → ∃ Θ : R.obj ((pull Φ q).obj N) ⟶ R.obj _,
          Θ ≫ R.map (toDirectImage b hq' N) =
            R.map (toDirectImage b hq N) ≫ g.hom ≫ R.map (α.app (T.obj N)) ≫ g.inv := by
  obtain ⟨α, hα, key⟩ := exists_iso_of_cylinders Y Y' h₀ h₁ h₂ hi₀ hi₁ hf₀ hf₁ hm₀ hm₁ hs hj hd a b
  refine ⟨α, hα, fun N => ?_⟩
  obtain ⟨g, hg⟩ := key N
  refine ⟨g, fun q q' hq hq' hsq => ?_⟩
  obtain ⟨Θ, hΘ⟩ := hg ((eqToHom (by rw [← pull_comp, hq, pull_id]) :
    pull Φ q ⋙ pull Φ d ⟶ 𝟭 _).app N)
  subst hsq
  have e : pull Φ (s ≫ q) = pull Φ q ⋙ pull Φ s := pull_comp Φ s q
  refine ⟨Θ ≫ R.map ((eqToHom e.symm).app N), ?_⟩
  rw [toDirectImage, toDirectImage, ← hΘ, Category.assoc, ← R.map_comp,
    ← b.homEquiv_naturality_left]
  congr 3
  simp [eqToHom_app, eqToHom_map]

end SatakeTheory.MainEquivalence
