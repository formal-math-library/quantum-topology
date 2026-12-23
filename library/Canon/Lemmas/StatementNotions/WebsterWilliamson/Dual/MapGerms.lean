import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.SheafMap

/-!
# The germs of maps of sheaves

Let the members of a projective system of sheaves `G` be constant over a closed subset near a point,
and let the sheaf `W` vanish outside this subset. Then the germs of the maps from `G` to `W` are the
maps between the stalks.

## Main results

* `WebsterWilliamson.exists_presheafHom`: a map between the stalks comes from a map of sheaves on a
  neighbourhood.
* `WebsterWilliamson.exists_app_eq_zero`: if the map between the stalks is zero, then the map of
  sheaves is zero on a smaller neighbourhood.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {R : Type} [CommRing R] {G W : Charts.WeilSheaf S F R}

section

variable {c q r : Chart S F} (φ : (presheafHom G.obj W.obj).obj (op c)) (x : q ⟶ c)

/-- A map between the restrictions of two sheaves is natural. -/
theorem app_map_presheafHom (y : r ⟶ q) (t : G.obj.obj (op q)) :
    φ.app (op (Over.mk (y ≫ x))) (G.obj.map y.op t) = W.obj.map y.op (φ.app (op (Over.mk x)) t) :=
  congr($(φ.naturality (Over.homMk y : Over.mk (y ≫ x) ⟶ Over.mk x).op) t)

theorem VanishesAt.presheafHom_app {t : G.obj.obj (op q)} {T : PrimeSpectrum q.ring}
    (h : VanishesAt G t T) : VanishesAt W (φ.app (op (Over.mk x)) t) T := by
  obtain ⟨r, y, hy, hT, h⟩ := h
  refine ⟨r, y, hy, hT, (app_map_presheafHom φ x y t).symm.trans ?_⟩
  exact (congrArg (φ.app (op (Over.mk (y ≫ x)))) h).trans (map_zero _)

end

/-- The restriction of the sections of the levels of a sheaf. -/
theorem levelSheaf_map {p q : LisseEtale S F} (f : q ⟶ p) (i : ℕ) :
    (levelSheaf G i).obj.map f.op = G.obj.map (chartMap f (le_refl i)).op :=
  congrArg (fun f ↦ G.obj.map (Quiver.Hom.op f)) (charts_map S F i f)

theorem germ_map_chartMap {P Q Q' : GeometricPoint S F} (b : Q' ⟶ Q) (a : Q ⟶ P) {i : ℕ}
    (s : G.obj.obj (op (Q.scheme.toChart i))) :
    germ (levelSheaf G i) (b ≫ a) (G.obj.map (chartMap b.1 (le_refl i)).op s) =
      germ (levelSheaf G i) a s := by
  rw [← levelSheaf_map]
  exact germ_map (levelSheaf G i) b a s

/-- The germ of the value of a map of sheaves only depends on the germ of the section. -/
theorem germ_presheafHom_app {P Q Q' : GeometricPoint S F} {n i : ℕ}
    (φ : (presheafHom G.obj W.obj).obj (op (Q.scheme.toChart n))) (b : Q' ⟶ Q) (h : i ≤ n)
    (a : Q' ⟶ P) {t t' : G.obj.obj (op (Q'.scheme.toChart i))}
    (ht : germ (levelSheaf G i) a t = germ (levelSheaf G i) a t') :
    germ (levelSheaf W i) a (φ.app (op (Over.mk (chartMap b.1 h))) t) =
      germ (levelSheaf W i) a (φ.app (op (Over.mk (chartMap b.1 h))) t') := by
  let φ' : G.obj.obj (op (Q'.scheme.toChart i)) →ₗ[R] W.obj.obj (op (Q'.scheme.toChart i)) :=
    (φ.app (op (Over.mk (chartMap b.1 h)))).hom
  have h₁ : VanishesAt G (p := Q'.scheme.toChart i) (t - t') Q'.prime :=
    (vanishesAt_levelSheaf_iff (M := G) _ _).1 ((germ_eq_zero_iff (levelSheaf G i) a _).1
      ((map_sub (germ (levelSheaf G i) a).hom t t').trans (sub_eq_zero.2 ht)))
  have h₂ : germ (levelSheaf W i) a (φ' (t - t')) = 0 :=
    (germ_eq_zero_iff (levelSheaf W i) a _).2 ((vanishesAt_levelSheaf_iff (M := W) _ _).2
      (h₁.presheafHom_app φ (chartMap b.1 h)))
  refine sub_eq_zero.1 ((map_sub (germ (levelSheaf W i) a).hom (φ' t) (φ' t')).symm.trans ?_)
  exact (congrArg (germ (levelSheaf W i) a) (map_sub φ' t t')).symm.trans h₂

variable {p : LisseEtale S F} {D U : Set (PrimeSpectrum p.ring)}

/-- The inverse image of a subset outside which a sheaf vanishes. -/
theorem VanishesOutside.preimage (hW : VanishesOutside D W) {p' : LisseEtale S F} (g : p' ⟶ p) :
    VanishesOutside (Weil.spectrumMap g ⁻¹' D) W :=
  fun _ _ x hx ↦ hW (x ≫ chartMap g le_rfl) hx

variable [IsNoetherianRing R] {P : GeometricPoint S F} (hD : IsClosed D) (hU : IsOpen U)
  (hG : ∀ i, IsConstantOver (D ∩ U) (levelSheaf G i)) (hW : VanishesOutside D W)
  {f : P.scheme ⟶ p} (hf : IsEtale f) (hP : Weil.spectrumMap f P.prime ∈ D ∩ U) (n : ℕ)

include hD hU hG hW hf hP

/-- A compatible family of maps between the stalks comes, up to the level `n`, from a map of sheaves
on a neighbourhood of the point. -/
theorem exists_presheafHom
    [∀ i, Module.FinitePresentation R (P.toPoint.sheafFiber.obj (levelSheaf W i) : ModuleCat.{0} R)]
    (ψ : levelSystem G ⋙ P.toPoint.sheafFiber ⟶ levelSystem W ⋙ P.toPoint.sheafFiber) :
    ∃ (Q : GeometricPoint S F) (a : Q ⟶ P)
      (φ : (presheafHom G.obj W.obj).obj (op (Q.scheme.toChart n))),
      ∀ (i : ℕ) (h : i ≤ n) {Q' : GeometricPoint S F} (b : Q' ⟶ Q)
        (t : G.obj.obj (op (Q'.scheme.toChart i))),
        germ (levelSheaf W i) (b ≫ a) (φ.app (op (Over.mk (chartMap b.1 h))) t) =
          ψ.app (op i) (germ (levelSheaf G i) (b ≫ a) t) := by
  obtain ⟨Q₁, a₁, σ, h₁, h₂, h₃⟩ := exists_representsOver hD hU hG hf hP n
  obtain ⟨Q₂, a₂, τ, h₄, h₅⟩ := exists_isCompatible W P n
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨Q, b₁, b₂, -⟩ := IsCofilteredOrEmpty.cone_objs (Over.mk a₁) (Over.mk a₂)
  obtain ⟨φ, hφ, -⟩ := existsUnique_presheafHom (h₂.comp_map b₁.left.1)
    (((hD.preimage (Weil.spectrumMap (a₁.1 ≫ f)).continuous).preimage
      (Weil.spectrumMap b₁.left.1).continuous)) (fun i h ↦ (h₃ i h).comp b₁.left.1)
    ((hW.preimage (a₁.1 ≫ f)).preimage b₁.left.1) ((h₅.comp_map b₂.left.1).map_comp ψ)
  refine ⟨Q.left, Q.hom, φ, fun i h Q' b t ↦ ?_⟩
  have key {K : Charts.WeilSheaf S F R} {M : ModuleCat.{0} R} {Q₁ Q : GeometricPoint S F}
      {a₁ : Q₁ ⟶ P} {a : Q ⟶ P} {b : Q ⟶ Q₁} (hb : b ≫ a₁ = a)
      {σ : M ⟶ K.obj.obj (op (Q₁.scheme.toChart i))}
      {ρ : M ⟶ P.toPoint.sheafFiber.obj (levelSheaf K i)}
      (hσ : σ ≫ germ (levelSheaf K i) a₁ = ρ) (v : M) :
      germ (levelSheaf K i) a (K.obj.map (chartMap b.1 (le_refl i)).op (σ v)) = ρ v := by
    subst hb
    exact (germ_map_chartMap b a₁ (σ v)).trans congr($hσ v)
  let v := germ (levelSheaf G i) (b ≫ Q.hom) t
  let s : G.obj.obj (op (Q.left.scheme.toChart i)) :=
    G.obj.map (chartMap b₁.left.1 (le_refl i)).op (σ i h v)
  let d : W.obj.obj (op (Q.left.scheme.toChart i)) :=
    φ.app (op (Over.mk (chartMap (𝟙 Q.left.scheme) h))) s
  have h₆ : germ (levelSheaf G i) (b ≫ Q.hom) (G.obj.map (chartMap b.1 (le_refl i)).op s) = v :=
    (germ_map_chartMap b Q.hom s).trans (key (Over.w b₁) (h₁ i h) v)
  have h₇ := app_map_presheafHom φ (chartMap (𝟙 Q.left.scheme) h) (chartMap b.1 (le_refl i)) s
  rw [chartMap_comp, Category.comp_id] at h₇
  have h₈ : d = W.obj.map (chartMap b₂.left.1 (le_refl i)).op (τ i h (ψ.app (op i) v)) := by
    have := hφ i h
    rw [levelSheaf_map, levelSheaf_map] at this
    exact congr($this v)
  have h₉ : germ (levelSheaf W i) Q.hom d = ψ.app (op i) v :=
    (congrArg (germ (levelSheaf W i) Q.hom) h₈).trans (key (Over.w b₂) (h₄ i h) (ψ.app (op i) v))
  exact (germ_presheafHom_app φ b h (b ≫ Q.hom) h₆.symm).trans
    ((congrArg (germ (levelSheaf W i) (b ≫ Q.hom)) h₇).trans
      ((germ_map_chartMap b Q.hom d).trans h₉))

/-- A map of sheaves near a point that gives the zero map between the stalks is zero on a smaller
neighbourhood. -/
theorem exists_app_eq_zero {Q : GeometricPoint S F} (a : Q ⟶ P)
    (φ : (presheafHom G.obj W.obj).obj (op (Q.scheme.toChart n)))
    (hφ : ∀ (i : ℕ) (h : i ≤ n) {Q' : GeometricPoint S F} (b : Q' ⟶ Q)
      (t : G.obj.obj (op (Q'.scheme.toChart i))),
      germ (levelSheaf W i) (b ≫ a) (φ.app (op (Over.mk (chartMap b.1 h))) t) = 0) :
    ∃ (Q' : GeometricPoint S F) (b : Q' ⟶ Q),
      (presheafHom G.obj W.obj).map (chartMap b.1 (le_refl n)).op φ =
        (0 : (Over.forget _).op ⋙ G.obj ⟶ (Over.forget _).op ⋙ W.obj) := by
  have hQ : Weil.spectrumMap (a.1 ≫ f) Q.prime ∈ D ∩ U := by rwa [spectrumMap_prime]
  obtain ⟨Q₁, a₁, σ, h₁, h₂, h₃⟩ := exists_representsOver hD hU hG (a.2.1.comp hf) hQ n
  let N := levelSystem G ⋙ Q.toPoint.sheafFiber
  let s (i : Fin (n + 1)) (v : N.obj (op i.1)) : W.obj.obj (op (Q₁.scheme.toChart i)) :=
    φ.app (op (Over.mk (chartMap a₁.1 (Nat.le_of_lt_succ i.2)))) (σ i (Nat.le_of_lt_succ i.2) v)
  let O : Set (PrimeSpectrum Q₁.scheme.ring) := ⋂ (i : Fin (n + 1)) (v : N.obj (op i.1)),
    {T | VanishesAt W (p := Q₁.scheme.toChart i) (s i v) T}
  have hO : IsOpen O := isOpen_iInter_of_finite fun i ↦ by
    have : Finite (N.obj (op i.1)) := (hG i Q (a.1 ≫ f) (a.2.1.comp hf) hQ).1
    exact isOpen_iInter_of_finite fun v ↦ isOpen_setOf_vanishesAt_chart (G := W)
      (p := Q₁.scheme.toChart i) (s i v)
  have hO' : Q₁.prime ∈ O := Set.mem_iInter₂.2 fun i v ↦ (vanishesAt_levelSheaf_iff (M := W) _ _).1
    ((germ_eq_zero_iff (levelSheaf W i) (a₁ ≫ a) _).1 (hφ i (Nat.le_of_lt_succ i.2) a₁ _))
  obtain ⟨Q₂, c, hc⟩ := Q₁.exists_range_subset hO hO'
  refine ⟨Q₂, c ≫ a₁, ?_⟩
  refine (existsUnique_presheafHom (W := W) (h₂.comp_map c.1)
    (((hD.preimage (Weil.spectrumMap (a₁.1 ≫ a.1 ≫ f)).continuous).preimage
      (Weil.spectrumMap c.1).continuous)) (fun i h ↦ (h₃ i h).comp c.1)
    ((hW.preimage (a₁.1 ≫ a.1 ≫ f)).preimage c.1) (τ := fun i h ↦ 0) fun i j h h' ↦ ?_).unique
      (fun i h ↦ ?_) fun i h ↦ comp_zero
  · exact comp_zero.trans zero_comp.symm
  · have h₄ := presheafHom_map_app (F := G.obj) (G := W.obj) (chartMap (𝟙 Q₂.scheme) h)
      (chartMap (c ≫ a₁).1 (le_refl n)) (chartMap (c.1 ≫ a₁.1) h)
        ((chartMap_comp _ _ h (le_refl n)).trans (by rw [Category.id_comp]; rfl)) φ
    rw [h₄, levelSheaf_map]
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    have h₅ := app_map_presheafHom φ (chartMap a₁.1 h) (chartMap c.1 (le_refl i)) (σ i h v)
    rw [chartMap_comp] at h₅
    refine h₅.trans (Weil.eq_zero_of_vanishesAt (K := levelSheaf W i) fun T ↦
      (vanishesAt_levelSheaf_iff (M := W) _ _).2 (.map (chartMap c.1 (le_refl i)) ?_))
    exact Set.mem_iInter₂.1 (hc ⟨T, rfl⟩) ⟨i, Nat.lt_succ_of_le h⟩ v

end WebsterWilliamson
