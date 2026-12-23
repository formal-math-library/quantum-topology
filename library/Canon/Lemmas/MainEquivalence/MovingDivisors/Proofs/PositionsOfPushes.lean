import Canon.Lemmas.MainEquivalence.MovingDivisors.CellSystems
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExtendedFunctions
import Canon.Lemmas.MainEquivalence.MovingDivisors.TriplePoints

/-!
# Positions of frames for bundles with a push

Let a bundle for `G` be induced from a bundle for a group `P`, and let the latter have a push along
a section `s` of a line.  Up to points of the groups, the position of frames is then the value of
the cocharacter at `s`.  So functions of the products `b λ (s) h` that are defined for all `s` give
functions of the frames, also where `s` is zero.

For a Borel subgroup and the matrices that describe such products, all entries extend in this way,
and no first row has a common zero.

## Main results

* `MainEquivalence.PushMap.IsInducedFrom.exists_position`: the positions.
* `MainEquivalence.PushMap.IsInducedFrom.exists_isPositionFunction`: functions that extend.
* `MainEquivalence.IsCellSystem.hasPositionFunctions`: the matrices of a Borel subgroup.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open HopfAlgebra LanglandsStatement LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Positions

variable {k : Type u} [CommRing k] {X P G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj G]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] {A₀ S A : CommAlgCat.{u} k}
  {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))} {s : SectionOfLine ℓ}
  {j : P ⟶ G} [IsMonHom j]
  {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op) (E.pullback (s.partMap f))
    (inducedAlong j F)}
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
  (w : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hw : w.hom ≫ s.toFun = s'.toFun)
  {c : Contraction P} {Q : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A))}
  {m : MapOver (𝟙 _) (inducedAlong j Q) E}
  {p : PushMap c s' Q (X ◁ (algSpec (.of k)).map (g ≫ f).op) F}

namespace PushMap.IsInducedFrom

include w hw

/-- **The positions of frames for a bundle with a push**: on a cover they are the values of the
cocharacter at the section, up to points of the groups. -/
theorem exists_position (h : p.IsInducedFrom j m θ) :
    ∃ (V : SchemeTorsor P (tripleFrames F ℓ g f E).tot) (b : V.tot ⟶ P) (δ : V.tot ⟶ G),
      ∀ {W : Over (Spec (CommRingCat.of k))} (v : W ⟶ V.tot) (u : W ⟶ lineUnits k),
        v ≫ V.proj ≫ tripleLine F ℓ g f E ≫ s.toFun = u ≫ lineUnitsInclusion k →
          IsFramePosition θ (v ≫ V.proj ≫ tripleFst F ℓ g f E) (v ≫ V.proj ≫ tripleSnd F ℓ g f E)
            ((v ≫ b ≫ j) * (u ≫ c.cocharacter ≫ j) * (v ≫ δ)) := by
  let T := tripleFrames F ℓ g f E
  let V := Q.pullback T.proj
  have hz : Q.pullbackFst T.proj ≫ Q.proj = V.proj ≫ T.proj := Q.pullbackFst_proj _
  have hl₀ : (V.proj ≫ tripleLine F ℓ g f E) ≫ ℓ.proj =
      (V.proj ≫ T.proj) ≫ X ◁ (algSpec (.of k)).map f.op := by
    rw [Category.assoc, tripleLine_proj, Category.assoc]
  let l : V.tot ⟶ L.tot := w.isPullback.lift _ _ hl₀
  have hl : l ≫ L.proj = V.proj ≫ T.proj := w.isPullback.lift_snd _ _ hl₀
  have hl₁ : V.proj ≫ tripleLine F ℓ g f E ≫ s.toFun = l ≫ s'.toFun := by
    rw [← hw, w.isPullback.lift_fst_assoc, Category.assoc]
  let y : V.tot ⟶ (Q.prod L).tot := (Q.isPullback_prodFst L).lift _ l (hz.trans hl.symm)
  have hy₁ : y ≫ Q.prodFst L = Q.pullbackFst T.proj := (Q.isPullback_prodFst L).lift_fst ..
  have hy₂ : y ≫ Q.prodSnd L = l := (Q.isPullback_prodFst L).lift_snd ..
  have hy : y ≫ (Q.prod L).proj = V.proj ≫ T.proj := by
    rw [Q.prod_proj, reassoc_of% hy₁, hz]
  obtain ⟨b, hb⟩ := F.exists_eq_act (y ≫ p.hom) (V.proj ≫ tripleSnd F ℓ g f E) (by
    rw [Category.assoc, Category.assoc, p.hom_proj, tripleSnd_proj, reassoc_of% hy])
  obtain ⟨δ, hδ⟩ := E.exists_eq_act (Q.pullbackFst T.proj ≫ toInducedAlong j Q ≫ m.hom)
    (V.proj ≫ tripleFst F ℓ g f E) (by
      rw [Category.assoc, Category.assoc, Category.assoc, m.isPullback.w, Category.comp_id,
        toInducedAlong_proj, hz]
      rfl)
  refine ⟨V, b⁻¹, δ, fun {W} v u hu => ?_⟩
  rw [hl₁] at hu
  obtain ⟨a, ha⟩ := SectionOfLine.exists_partMap_eq w hw ((Category.assoc _ _ _).trans hu)
  have h₁ := (h.isFramePosition (x := v ≫ y) (u := u) (a := a)
    (by rw [Category.assoc, reassoc_of% hy₂, hu])
    (by rw [ha, Category.assoc, Category.assoc, hl, hy])).act (v ≫ δ) (v ≫ b)
  rw [hδ, hb]
  simpa only [comp_lift_assoc, Category.assoc, reassoc_of% hy₁, GrpObj.inv_comp,
    GrpObj.comp_inv] using h₁

end PushMap.IsInducedFrom

end Positions

section Functions

variable {k : Type u} [Field k] [IsAlgClosed k] {X P G : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [GrpObj P] [Flat P.hom] [GrpObj G] [IsAffineHom G.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom] {A₀ S A : CommAlgCat.{u} k}
  {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))} {s : SectionOfLine ℓ}
  {j : P ⟶ G} [IsMonHom j]
  {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op) (E.pullback (s.partMap f))
    (inducedAlong j F)} {d : ℕ} (hs : s.HasDegree d)
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
  (w : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hw : w.hom ≫ s.toFun = s'.toFun)
  {c : Contraction P} {Q : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A))}
  {m : MapOver (𝟙 _) (inducedAlong j Q) E}
  {p : PushMap c s' Q (X ◁ (algSpec (.of k)).map (g ≫ f).op) F}

include hs w hw

/-- **Functions of the position that extend**: those which are, up to a power of `s`, functions of
all products `b λ (s) h`.  On a cover the extension is such a function. -/
theorem PushMap.IsInducedFrom.exists_isPositionFunction (h : p.IsInducedFrom j m θ) :
    ∃ (V : SchemeTorsor P (tripleFrames F ℓ g f E).tot) (σ : V.tot ⟶ (P ⊗ lineMonoid k) ⊗ G),
      ∀ (n : ℕ) (a : G ⟶ lineMonoid k) (Φ : (P ⊗ lineMonoid k) ⊗ G ⟶ lineMonoid k),
        (∀ {W : Over (Spec (CommRingCat.of k))} (b : W ⟶ P) (u : W ⟶ lineUnits k) (h : W ⟶ G),
          lift (lift b (u ≫ lineUnitsInclusion k)) h ≫ Φ = (u ≫ lineUnitsInclusion k) ^ n *
            (((b ≫ j) * (u ≫ c.cocharacter ≫ j) * h) ≫ a)) →
          ∃ h, IsPositionFunction θ n a h ∧ V.proj ≫ h = σ ≫ Φ := by
  have : Mono (s.partMap f) := SectionOfLine.mono_partMap _ _
  obtain ⟨V, b, δ, hV⟩ := h.exists_position w hw
  let σ := lift (lift b (V.proj ≫ tripleLine F ℓ g f E ≫ s.toFun)) δ
  refine ⟨V, σ, fun n a Φ hΦ => ?_⟩
  have key {W : Over (Spec (CommRingCat.of k))} (v : W ⟶ V.tot) {u : W ⟶ lineUnits k} {ε : W ⟶ G}
      (hu : v ≫ V.proj ≫ tripleLine F ℓ g f E ≫ s.toFun = u ≫ lineUnitsInclusion k)
      (hε : IsFramePosition θ (v ≫ V.proj ≫ tripleFst F ℓ g f E)
        (v ≫ V.proj ≫ tripleSnd F ℓ g f E) ε) :
      v ≫ σ ≫ Φ = (u ≫ lineUnitsInclusion k) ^ n * ε ≫ a := by
    rw [comp_lift_assoc, comp_lift, hu, hΦ, ← (hV v u hu).unique hε, Category.assoc]
  have hφ : V.act ≫ σ ≫ Φ = fst V.tot P ≫ σ ≫ Φ := by
    have := V.flat
    have := (tripleFrames F ℓ g f E).flat
    have : Flat (fst V.tot P).left := SchemeTorsor.flat_trivialProj _ _
    have : Flat (fst V.tot P ≫ V.proj ≫ (tripleFrames F ℓ g f E).proj).left :=
      inferInstanceAs (Flat (_ ≫ _ ≫ _))
    refine hs.hom_ext f (q := fst V.tot P ≫ V.proj ≫ (tripleFrames F ℓ g f E).proj)
      fun {W} z x hx => ?_
    have hx' : x ≫ s.partMap f = (z ≫ fst V.tot P ≫ V.proj) ≫ (tripleFrames F ℓ g f E).proj := by
      simpa using hx.symm
    obtain ⟨u, hu⟩ := exists_triple_units hx'
    obtain ⟨ε, hε⟩ := exists_triple_position θ hx'
    have h₁ := key (z ≫ V.act) (u := u) (ε := ε) (by simpa [reassoc_of% V.act_proj] using hu)
      (by simpa [reassoc_of% V.act_proj] using hε)
    have h₂ := key (z ≫ fst V.tot P) (u := u) (ε := ε) (by simpa using hu) (by simpa using hε)
    exact (Category.assoc _ _ _).symm.trans (h₁.trans (h₂.symm.trans (Category.assoc _ _ _)))
  obtain ⟨h, hh, -⟩ := V.existsUnique_desc (σ ≫ Φ) hφ
  refine ⟨h, fun {W t u ε} hu hε => (V.pullback t).cancel_proj ?_, hh⟩
  have e := key (V.pullbackFst t) (u := (V.pullback t).proj ≫ u) (ε := (V.pullback t).proj ≫ ε)
    (by rw [V.pullbackFst_proj_assoc, hu, Category.assoc])
    (by rw [V.pullbackFst_proj_assoc, V.pullbackFst_proj_assoc]; exact hε.comp _)
  rw [← hh, V.pullbackFst_proj_assoc] at e
  rw [e, MonObj.comp_mul, MonObj.comp_pow, Category.assoc, Category.assoc]

end Functions

section Cells

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A₀ S A : CommAlgCat.{u} k}
  {F : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op A))}
  {s : SectionOfLine ℓ}

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op)
    (E.pullback (s.partMap f)) (inducedAlong P.borelInclusion F)}
  {r : ℕ} {d : Fin r → ℕ} {C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H} {n : Fin r → ℕ}
  {m : ℕ} (hs : s.HasDegree m)
  {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
  (w : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hw : w.hom ≫ s.toFun = s'.toFun)
  {c : Contraction P.borelGroup} (hC : IsCellSystem P C n c)

include hs w hw hC

/-- **For a bundle with a push** the entries of the matrices extend, and the first rows have no
common zeros. -/
theorem IsCellSystem.hasPositionFunctions
    {Q : SchemeTorsor P.borelGroup (X ⊗ (algSpec (.of k)).obj (op A))}
    {m : MapOver (𝟙 _) (inducedAlong P.borelInclusion Q) E}
    {p : PushMap c s' Q (X ◁ (algSpec (.of k)).map (g ≫ f).op) F}
    (h : p.IsInducedFrom P.borelInclusion m θ) :
    HasPositionFunctions C n θ ∧ ∀ x, ¬ IsDegeneratePoint C n θ x := by
  obtain ⟨V, σ, key⟩ := h.exists_isPositionFunction hs w hw
  refine ⟨fun i p q => ?_, fun x ⟨i, t, ht, _⟩ => ?_⟩
  · obtain ⟨Φ, hΦ, -⟩ := hC.exists_function i
    exact (key _ _ _ (hΦ p q)).imp fun _ => And.left
  · obtain ⟨Φ, hΦ, hΦ'⟩ := hC.exists_function i
    obtain ⟨t, rfl⟩ := V.surjective.surj t
    have h₁ : Ideal.span (Set.range fun q => coordinateOfMap (σ ≫ Φ 0 q)) = ⊤ := by
      have h₂ := congrArg (Ideal.map σ.left.appTop.hom) hΦ'
      rwa [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h₂
    have h₂ : t ∈ (⊤ : V.tot.left.Opens) := trivial
    rw [← iSup_basicOpen_of_span_eq_top _ _ h₁] at h₂
    simp only [TopologicalSpace.Opens.mem_iSup, Set.mem_range, exists_prop,
      exists_exists_eq_and] at h₂
    obtain ⟨q, hq⟩ := h₂
    obtain ⟨h, hh, hh'⟩ := key _ _ _ (hΦ 0 q)
    rw [← hh'] at hq
    exact ht q h hh ((Scheme.preimage_basicOpen_top V.proj.left (coordinateOfMap h)).ge hq)

end Cells

end MainEquivalence

end
