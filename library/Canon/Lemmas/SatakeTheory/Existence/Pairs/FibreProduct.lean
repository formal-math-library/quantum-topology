import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex

/-!
# The homotopy category of a fibre product over a nerve

A simplex of the fibre product of two maps to the nerve of a category is a pair of simplices with
one image.  As a simplex of a nerve is determined by its edges, the arrows of the homotopy category
of the fibre product are the pairs of arrows with one image too.

## Main results

* `SatakeTheory.isPullbackFunctor_fibreProduct`: the homotopy category of the fibre product is the
  pullback of those of its factors.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat
open SSet.ArrowVertex (pullbackMk fst_pullbackMk snd_pullbackMk pullbackSimplex
  fst_pullbackSimplex snd_pullbackSimplex)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

variable {S : Type u} [Category.{v} S] {X Y : SSet.{max u v}} (p : X ⟶ nerve S) (q : Y ⟶ nerve S)
  [Quasicategory X] [Quasicategory Y] [Quasicategory (pullback p q)]

variable {p q} in
/-- Edges of the fibre product are homotopic when both components are. -/
theorem homMk_eq_of_components {a b : (pullback p q) _⦋0⦌} {e e' : Edge a b}
    (h₁ : HomotopyCategory.homMk (e.map (pullback.fst p q)).toTruncated =
      HomotopyCategory.homMk (e'.map (pullback.fst p q)).toTruncated)
    (h₂ : HomotopyCategory.homMk (e.map (pullback.snd p q)).toTruncated =
      HomotopyCategory.homMk (e'.map (pullback.snd p q)).toTruncated) :
    HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated := by
  let π := pullback.fst p q
  let ρ := pullback.snd p q
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (e.map π) (Edge.id _) (e'.map π)).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h₁))
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (e.map ρ) (Edge.id _) (e'.map ρ)).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h₂))
  have hc : ∀ {n : ℕ} (x : (pullback p q) _⦋n⦌), p.app _ (π.app _ x) = q.app _ (ρ.app _ x) :=
    fun x => congrArg (fun k : pullback p q ⟶ nerve S => k.app _ x) pullback.condition
  have hs : p.app _ s.simplex = q.app _ t.simplex := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₂, t.d₂]
      exact hc e.edge
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₀, t.d₀]
      exact (congrArg (p.app _) (σ_naturality_apply π 0 b).symm).trans
        ((hc _).trans (congrArg (q.app _) (σ_naturality_apply ρ 0 b)))
  have hf := fst_pullbackSimplex s.simplex t.simplex hs
  have hg := snd_pullbackSimplex s.simplex t.simplex hs
  have r : Edge.CompStruct e (Edge.id b) e' :=
    Edge.CompStruct.mk (pullbackSimplex s.simplex t.simplex hs)
      (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact s.d₂)
        (by rw [δ_naturality_apply, hg]; exact t.d₂))
      (pullback_simplex_ext
        (by rw [δ_naturality_apply, hf]; exact s.d₀.trans (σ_naturality_apply π 0 b).symm)
        (by rw [δ_naturality_apply, hg]; exact t.d₀.trans (σ_naturality_apply ρ 0 b).symm))
      (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact s.d₁)
        (by rw [δ_naturality_apply, hg]; exact t.d₁))
  exact ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm)).trans
    ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨r⟩)

/-- **The homotopy category of a fibre product** is the pullback of those of its factors. -/
theorem isPullbackFunctor_fibreProduct :
    IsPullbackFunctor (mapHomotopyCategory ((truncation 2).map (pullback.fst p q)))
      (mapHomotopyCategory ((truncation 2).map (pullback.snd p q))) (indexFunctor q)
      (indexFunctor p) where
  isHomLift_map := fun {R T} f {a b} φ hφ => by
    subst_hom_lift (mapHomotopyCategory ((truncation 2).map (pullback.snd p q))) f φ
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
    refine isHomLift_homMk p (e.map (pullback.fst p q)) _ ?_
    refine (congrArg (fun k => k.app _ e.edge) (pullback.condition (f := p) (g := q))).trans ?_
    exact (mk₁_arrowBelow q (e.map (pullback.snd p q))).symm.trans
      (congrArg ComposableArrows.mk₁ (indexFunctor_map q _).symm)
  exists_obj := fun y x h => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    have h : p.app _ x = q.app _ y := nerveEquiv.injective h
    exact ⟨HomotopyCategory.mk (pullbackMk x y h),
      congrArg HomotopyCategory.mk (snd_pullbackMk x y h),
      congrArg HomotopyCategory.mk (fst_pullbackMk x y h)⟩
  existsUnique_hom := fun {R T} f {a b} ha hb ψ hψ => by
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
    subst ha hb
    obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq ψ
    have h : p.app _ d.edge = q.app _ g.edge :=
      (mk₁_arrowBelow p d).symm.trans ((congrArg ComposableArrows.arrowEquiv.symm
        ((congrArg Arrow.mk (indexFunctor_map p d)).symm.trans
          ((@arrowMk_eq_of_isHomLift _ _ _ _ (indexFunctor p) _ _ _ _ _ _ hψ).trans
            (congrArg Arrow.mk (indexFunctor_map q g))))).trans (mk₁_arrowBelow q g))
    have hf := fst_pullbackSimplex d.edge g.edge h
    have hs := snd_pullbackSimplex d.edge g.edge h
    let e : Edge a b := Edge.mk (pullbackSimplex d.edge g.edge h)
      (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact d.src_eq)
        (by rw [δ_naturality_apply, hs]; exact g.src_eq))
      (pullback_simplex_ext (by rw [δ_naturality_apply, hf]; exact d.tgt_eq)
        (by rw [δ_naturality_apply, hs]; exact g.tgt_eq))
    have he : e.map (pullback.fst p q) = d := Edge.ext hf
    have he' : e.map (pullback.snd p q) = g := Edge.ext hs
    let Ψ := mapHomotopyCategory ((truncation 2).map (pullback.snd p q))
    refine ⟨HomotopyCategory.homMk e.toTruncated, ⟨?_,
      congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) he⟩, ?_⟩
    · rw [← he']
      exact IsHomLift.map Ψ (HomotopyCategory.homMk e.toTruncated)
    · rintro φ ⟨hφ, hφψ⟩
      obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq φ
      refine homMk_eq_of_components (hφψ.trans
        (congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) he.symm)) ?_
      exact (@IsHomLift.eq_of_isHomLift _ _ _ _ Ψ _ _ _ _ hφ).symm.trans
        (congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) he'.symm)

end SatakeTheory
