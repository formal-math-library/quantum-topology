import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.RefinedNotions.WittSpectrum.Basic

/-!
# Reduced equivariant classes as pairs

A reduced twisted equivariant class of the space `BG` of a finite supergroup `G` is a pair `(α, β)`
of an anomaly `α`, a class of the point in the next degree, and a trivialisation `β` of its pullback
to `BG`.  These pairs are the points of a homotopy fibre, up to homotopy, and those with `α = 0` are
the classes of `BG` up to the classes of the point.

## Main definitions

* `RefinedNotions.ReducedPair`: the reduced classes of `BG`, as pairs `(α, β)`.
* `RefinedNotions.ReducedPair.anomaly`: the anomaly `α`.

## Main results

* `RefinedNotions.exists_loops_to_π₀_hoFiber`: a homotopy fibre over the component of a point.
* `RefinedNotions.exists_reducedClass_equiv`: the pairs with `α = 0` are the classes of `BG` modulo the
  point.
* `RefinedNotions.exists_supercohomologyModPoint_equiv`: they are those of supercohomology.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion StatementNotions FiniteSupergroup

universe u

namespace RefinedNotions

variable {A B : SSet.{u}} (f : A ⟶ B) (a : A _⦋0⦌)

/-- The class of the path of a point of the homotopy fibre over `f a`. -/
noncomputable def fibreClass {v : (hoFiber f (f.app _ a)) _⦋0⦌} {x : A _⦋0⦌}
    (hx : (hoPullback.fst _ _).app _ v = x) : hoVertex (f.app _ x) ⟶ hoVertex (f.app _ a) :=
  pathClass (y := SSet.yonedaEquiv (𝟙 Δ[0])) v hx (eq_of_point _ _) ≫
    eqToHom (congrArg hoVertex (const_app_vertex _ _))

variable {f a}

/-- Every class of paths to `f a` is that of a point of the homotopy fibre. -/
theorem exists_fibreClass_eq [SSet.KanComplex B] {x : A _⦋0⦌}
    (m : hoVertex (f.app _ x) ⟶ hoVertex (f.app _ a)) :
    ∃ (v : (hoFiber f (f.app _ a)) _⦋0⦌) (hx : (hoPullback.fst _ _).app _ v = x),
      fibreClass f a hx = m := by
  obtain ⟨v, hx, hy, hv⟩ := exists_pathClass_eq (a := f)
    (b := (SSet.const (f.app _ a) : Δ[0] ⟶ B)) (x := x) (y := SSet.yonedaEquiv (𝟙 Δ[0]))
    (m ≫ eqToHom (congrArg hoVertex (const_app_vertex _ _).symm))
  refine ⟨v, hx, (congrArg (· ≫ _) hv).trans ?_⟩
  simp

/-- Points of the homotopy fibre are in one component exactly when their classes differ by the image
of a path. -/
theorem π₀_mk_eq_iff_fibreClass [SSet.KanComplex A] [SSet.KanComplex B]
    {v w : (hoFiber f (f.app _ a)) _⦋0⦌} {x y : A _⦋0⦌} (hx : (hoPullback.fst _ _).app _ v = x)
    (hy : (hoPullback.fst _ _).app _ w = y) :
    SSet.π₀.mk v = SSet.π₀.mk w ↔
      ∃ l : hoVertex x ⟶ hoVertex y, fibreClass f a hx = (hoMap f).map l ≫ fibreClass f a hy := by
  have := kanComplex_stdSimplex_zero.{u}
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  have ho (β : hoVertex o ⟶ hoVertex o) : β = 𝟙 _ := by
    obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq β
    exact edgeHom_of_point e
  refine (π₀_mk_eq_iff_pathClass (y := o) (y' := o) hx (eq_of_point _ _) hy (eq_of_point _ _)).trans
    ⟨fun ⟨l, β, h⟩ => ⟨l, ?_⟩, fun ⟨l, h⟩ => ⟨l, 𝟙 _, ?_⟩⟩
  · rw [ho β, hoMap_id] at h
    exact (congrArg (· ≫ _) ((Category.comp_id _).symm.trans h)).trans (Category.assoc _ _ _)
  · rw [hoMap_id]
    refine (Category.comp_id _).trans ?_
    exact (cancel_mono (eqToHom _)).1 (h.trans (Category.assoc _ _ _).symm)

variable (f a)

/-- **The homotopy fibre over `f a`.**  The points of the homotopy fibre of `f` over `f a` that lie
over the component of `a` are the loops at `f a`, up to the images of loops at `a`. -/
theorem exists_loops_to_π₀_hoFiber [SSet.KanComplex A] [SSet.KanComplex B] :
    ∃ φ : (hoVertex (f.app _ a) ⟶ hoVertex (f.app _ a)) → SSet.π₀ (hoFiber f (f.app _ a)),
      (∀ v (hv : (hoPullback.fst _ _).app _ v = a), φ (fibreClass f a hv) = SSet.π₀.mk v) ∧
      (∀ c, c ∈ Set.range φ ↔ SSet.mapπ₀ (hoPullback.fst _ _) c = SSet.π₀.mk a) ∧
      ∀ m n, φ m = φ n ↔ ∃ l : hoVertex a ⟶ hoVertex a, m = (hoMap f).map l ≫ n := by
  choose v hv h using fun m => exists_fibreClass_eq (f := f) (a := a) (x := a) m
  have key (m n) : SSet.π₀.mk (v m) = SSet.π₀.mk (v n) ↔
      ∃ l : hoVertex a ⟶ hoVertex a, m = (hoMap f).map l ≫ n :=
    (π₀_mk_eq_iff_fibreClass (hv m) (hv n)).trans (exists_congr fun l =>
      Iff.of_eq (congrArg₂ (fun m n => m = (hoMap f).map l ≫ n) (h m) (h n)))
  refine ⟨fun m => SSet.π₀.mk (v m), fun w hw => ?_, fun c => ⟨?_, fun hc => ?_⟩, key⟩
  · refine (π₀_mk_eq_iff_fibreClass (hv _) hw).2 ⟨𝟙 _, ?_⟩
    exact (h _).trans ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (hoMap_id f a).symm))
  · rintro ⟨m, rfl⟩
    exact congrArg SSet.π₀.mk (hv m)
  · obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq A hc.symm
    refine ⟨(hoMap f).map (edgeHom e) ≫ fibreClass f a rfl, ?_⟩
    refine (π₀_mk_eq_iff_fibreClass (hv _) rfl).2 ⟨edgeHom e, h _⟩

/-! ### Pairs of an anomaly and a trivialisation -/

section

variable (Y : Superspace.{0}) [SSet.KanComplex Y.X]
  (z : (Superspace.mapSpace (classifyingSuperspace point) Y) _⦋0⦌) (S : FiniteSupergroup.{0})

/-- The reduced twisted equivariant classes of `BG` in degree `n`, for the cohomology theory whose
space in degree `n + 1` is `Y`, with the zero `z`.  They are pairs `(α, β)` of a class of the point
in degree `n + 1`, the anomaly, and a trivialisation of its pullback to `BG`, up to homotopy: `α` is
a map from the point to `Y`, and `β` a path from its pullback to zero among the maps from `BG`.

See more: johnson-freyd-classification-topological-orders p.24 -/
noncomputable def ReducedPair : Type :=
  SSet.π₀ (hoFiber (Superspace.mapSpacePre (classifyingMap S.toPoint) Y)
    ((Superspace.mapSpacePre (classifyingMap S.toPoint) Y).app _ z))

variable {Y z S}

/-- The anomaly `α` of a reduced class `(α, β)`. -/
noncomputable def ReducedPair.anomaly :
    ReducedPair Y z S → SSet.π₀ (Superspace.mapSpace (classifyingSuperspace point) Y) :=
  SSet.mapπ₀ (hoPullback.fst _ _)

variable {E : SupercohomologyExtension}
  {ℓ₀ : E.cohomology.obj (op (classifyingSuperspace point)) → (hoVertex z ⟶ hoVertex z)}
  {ℓ : E.cohomology.obj (op (classifyingSuperspace S)) ≃
    (hoVertex ((Superspace.mapSpacePre (classifyingMap S.toPoint) Y).app _ z) ⟶
      hoVertex ((Superspace.mapSpacePre (classifyingMap S.toPoint) Y).app _ z))}

/-- **Reduced classes without anomaly.**  Let the classes in degree four be the loops at zero in the
spaces of maps to `Y`, compatibly with sums and with the pullback from the point.  Then the pairs
`(α, β)` with `α = 0` are the classes of `BG` modulo those of the point. -/
theorem exists_reducedClass_equiv (hℓ₀ : Function.Surjective ℓ₀)
    (hadd : ∀ a b, ℓ (a + b) = ℓ a ≫ ℓ b)
    (hmap : ∀ a, ℓ (E.cohomology.map (classifyingMap S.toPoint).op a) =
      (hoMap (Superspace.mapSpacePre (classifyingMap S.toPoint) Y)).map (ℓ₀ a)) :
    ∃ e : E.ReducedClass S ≃ {c : ReducedPair Y z S // c.anomaly = SSet.π₀.mk z},
      ∀ a v (hv : (hoPullback.fst _ _).app _ v = z),
        fibreClass _ z hv = ℓ a → (e (QuotientAddGroup.mk a)).1 = SSet.π₀.mk v := by
  have := FurtherProofs.kanComplex_mapSpace (classifyingSuperspace point) (Y := Y)
  have := FurtherProofs.kanComplex_mapSpace (classifyingSuperspace S) (Y := Y)
  obtain ⟨φ, hφ, hr, he⟩ :=
    exists_loops_to_π₀_hoFiber (Superspace.mapSpacePre (classifyingMap S.toPoint) Y) z
  have hl (c b) : ℓ (E.cohomology.map (classifyingMap S.toPoint).op c + b) =
      (hoMap (Superspace.mapSpacePre (classifyingMap S.toPoint) Y)).map (ℓ₀ c) ≫ ℓ b :=
    (hadd _ b).trans (congrArg (· ≫ ℓ b) (hmap c))
  have key (a b) : φ (ℓ a) = φ (ℓ b) ↔
      (QuotientAddGroup.mk a : E.ReducedClass S) = QuotientAddGroup.mk b := by
    refine (he _ _).trans ⟨fun ⟨l, h⟩ => ?_, fun h => ?_⟩
    · obtain ⟨c, rfl⟩ := hℓ₀ l
      obtain rfl := ℓ.injective (h.trans (hl c b).symm)
      refine ((QuotientAddGroup.eq (s := (E.cohomology.map _).hom.range)).2 ⟨c, ?_⟩).symm
      exact (neg_add_cancel_comm_assoc b _).symm
    · obtain ⟨c, hc⟩ := QuotientAddGroup.eq.1 h.symm
      refine ⟨ℓ₀ c, (congrArg ℓ ?_).trans (hl c b)⟩
      exact (add_neg_cancel_left b a).symm.trans ((congrArg (b + ·) hc.symm).trans (add_comm _ _))
  refine ⟨Equiv.ofBijective (Quotient.lift (fun a => ⟨φ (ℓ a), (hr _).1 ⟨_, rfl⟩⟩) fun a b hab =>
    Subtype.ext ((key a b).2 (Quotient.sound hab))) ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ h
    exact (key a b).1 (congrArg Subtype.val h)
  · rintro ⟨c, hc⟩
    obtain ⟨m, rfl⟩ := (hr c).2 hc
    exact ⟨QuotientAddGroup.mk (ℓ.symm m), Subtype.ext (congrArg φ (ℓ.apply_symm_apply m))⟩
  · intro a v hv h
    exact (congrArg φ h.symm).trans (hφ v hv)

/-- **Pairs without anomaly are the classes of supercohomology modulo the point**, if the lowest
homotopy group of the extension comes from the equivariant cohomology of the point.

See more: johnson-freyd-classification-topological-orders p.29 -/
theorem exists_supercohomologyModPoint_equiv (h : Function.Surjective E.forgetAction)
    (hℓ₀ : Function.Surjective ℓ₀) (hadd : ∀ a b, ℓ (a + b) = ℓ a ≫ ℓ b)
    (hmap : ∀ a, ℓ (E.cohomology.map (classifyingMap S.toPoint).op a) =
      (hoMap (Superspace.mapSpacePre (classifyingMap S.toPoint) Y)).map (ℓ₀ a)) :
    ∃ e : SupercohomologyModPoint S ≃ {c : ReducedPair Y z S // c.anomaly = SSet.π₀.mk z},
      ∀ (a : supercohomologyFour.obj (op (classifyingSuperspace S))) v
        (hv : (hoPullback.fst _ _).app _ v = z), fibreClass _ z hv = ℓ (E.inclClass.app _ a) →
          (e (QuotientAddGroup.mk a)).1 = SSet.π₀.mk v := by
  obtain ⟨e, he⟩ := exists_reducedClass_equiv hℓ₀ hadd hmap
  exact ⟨(Equiv.ofBijective _ (SupercohomologyExtension.comparison_bijective h)).trans e,
    fun a v hv hva => he _ v hv hva⟩

end

end RefinedNotions
